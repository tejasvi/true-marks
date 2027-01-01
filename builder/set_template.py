"""set_template.py: set the chat template of a folder built by build_file.py (v1 -> v2), changing nothing else.

    python3 -I set_template.py FOLDER TEMPLATE_FILE OUT_DIR [--v1-manifest-sha256 HEX] [--tensors-sha256 HEX]

FOLDER holds the v1 MANIFEST.sha256 and tokenizer_config.json of a built folder. Its other files may be absent: a file
that the v1 MANIFEST lists and FOLDER holds must have its listed sha256; an absent one keeps its v1 line.
TEMPLATE_FILE's text (UTF-8, taken unchanged: no line feed added or removed) becomes the value of "chat_template".
OUT_DIR receives two files:
  - tokenizer_config.json: the v1 bytes with only the JSON string value of the top-level key "chat_template" replaced by
    the template's text, encoded as build_file.py writes strings (json.dumps, ensure_ascii=False); every other byte stays;
  - MANIFEST.sha256 (v2): v1's header lines, then two header lines that name the template's sha256 and the v1 MANIFEST's
    sha256, then v1's file lines in v1's order with only the sha256 of tokenizer_config.json replaced.
OUT_DIR may be FOLDER itself: the two files are then replaced in place, after every check has passed.
Checks (nothing is written if one fails):
  - the v1 MANIFEST lists tokenizer_config.json with the sha256 of FOLDER's copy, and lists TENSORS.sha256 (with the given
    sha256 if --tensors-sha256 is passed); with --v1-manifest-sha256 the v1 MANIFEST has that sha256;
  - FOLDER holds no chat_template.jinja or chat_template.json (the library would take either over the field);
  - the key occurs once at the top level with a string value, and json.dumps of the old value gives back the old bytes;
  - the new file parses; its chat_template equals the template's text; every other top-level field equals v1's, in the same
    order; the new bytes before and after the replaced value equal v1's."""
import argparse
import hashlib
import json
import os
import sys

KEY = '\n  "chat_template": "'


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 24), b''):
            h.update(blk)
    return h.hexdigest()


def fail(msg):
    print('REFUSED:', msg)
    sys.exit(1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('folder')
    ap.add_argument('template')
    ap.add_argument('out')
    ap.add_argument('--v1-manifest-sha256', default=None)
    ap.add_argument('--tensors-sha256', default=None)
    a = ap.parse_args()

    man_raw = open(os.path.join(a.folder, 'MANIFEST.sha256'), 'rb').read()
    v1_sha = sha_bytes(man_raw)
    if a.v1_manifest_sha256 and v1_sha != a.v1_manifest_sha256:
        fail('the v1 MANIFEST has sha256 %s, not %s' % (v1_sha, a.v1_manifest_sha256))
    header, files = [], []
    for line in man_raw.decode('utf-8').split('\n'):
        if not line:
            continue
        if line.startswith('#'):
            header.append(line)
        else:
            h, name = line.split('  ', 1)
            files.append((h, name))
    listed = dict((n, h) for h, n in files)
    if 'tokenizer_config.json' not in listed or 'TENSORS.sha256' not in listed:
        fail('the v1 MANIFEST does not list tokenizer_config.json and TENSORS.sha256')
    if a.tensors_sha256 and listed['TENSORS.sha256'] != a.tensors_sha256:
        fail('the v1 MANIFEST lists TENSORS.sha256 as %s, not %s' % (listed['TENSORS.sha256'], a.tensors_sha256))
    for extra in ('chat_template.jinja', 'chat_template.json'):
        if os.path.exists(os.path.join(a.folder, extra)):
            fail('%s is in the folder; it would take precedence over the field' % extra)
    present, absent = [], []
    for h, name in files:
        p = os.path.join(a.folder, name)
        if os.path.isfile(p):
            got = sha_file(p)
            if got != h:
                fail('%s has sha256 %s, the v1 MANIFEST lists %s' % (name, got, h))
            present.append(name)
        else:
            absent.append(name)

    old_raw = open(os.path.join(a.folder, 'tokenizer_config.json'), 'rb').read()
    old = old_raw.decode('utf-8')
    t_raw = open(a.template, 'rb').read()
    t = t_raw.decode('utf-8')
    if t.encode('utf-8') != t_raw:
        fail('the template does not round-trip through UTF-8')
    if old.count(KEY) != 1:
        fail('the top-level string key "chat_template" occurs %d times, not once' % old.count(KEY))
    start = old.index(KEY) + len(KEY) - 1
    old_value, end = json.decoder.scanstring(old, start + 1)
    d_old = json.loads(old)
    if d_old.get('chat_template') != old_value:
        fail('the located value is not the top-level chat_template')
    if json.dumps(old_value, ensure_ascii=False) != old[start:end]:
        fail('the v1 value is not written as json.dumps(ensure_ascii=False) writes it')
    new = old[:start] + json.dumps(t, ensure_ascii=False) + old[end:]
    new_raw = new.encode('utf-8')
    d_new = json.loads(new)
    if d_new['chat_template'] != t:
        fail('the new chat_template is not the template text')
    if list(d_new) != list(d_old) or any(d_new[k] != d_old[k] for k in d_old if k != 'chat_template'):
        fail('a field other than chat_template differs')
    before, after = old[:start].encode('utf-8'), old[end:].encode('utf-8')
    if not (old_raw.startswith(before) and old_raw.endswith(after) and new_raw.startswith(before)
            and new_raw.endswith(after)):
        fail('bytes outside the value differ')
    new_sha = sha_bytes(new_raw)

    tname = os.path.basename(a.template)
    header2 = header + [
        '# v2: tokenizer_config.json with "chat_template" set to the text of %s (sha256 %s, %d bytes); nothing else '
        'changed' % (tname, sha_bytes(t_raw), len(t_raw)),
        '# derived from the v1 MANIFEST.sha256 (sha256 %s)' % v1_sha]
    lines = header2 + ['%s  %s' % (new_sha if n == 'tokenizer_config.json' else h, n) for h, n in files]
    man2 = ('\n'.join(lines) + '\n').encode('utf-8')

    os.makedirs(a.out, exist_ok=True)
    tc_path = os.path.join(a.out, 'tokenizer_config.json')
    man_path = os.path.join(a.out, 'MANIFEST.sha256')
    for path, data in ((tc_path, new_raw), (man_path, man2)):
        tmp = path + '.part'
        with open(tmp, 'wb') as f:
            f.write(data)
        os.replace(tmp, path)
    print('template %s sha256 %s (%d bytes)' % (tname, sha_bytes(t_raw), len(t_raw)))
    print('v1 MANIFEST sha256 %s; files checked in the folder: %s; carried from v1 lines: %s'
          % (v1_sha, ', '.join(present), ', '.join(absent) if absent else 'none'))
    print('tokenizer_config.json v1 %s -> v2 %s' % (listed['tokenizer_config.json'], new_sha))
    print('TENSORS.sha256 %s (unchanged)' % listed['TENSORS.sha256'])
    print('v2 MANIFEST sha256 %s' % sha_bytes(man2))


if __name__ == '__main__':
    main()
