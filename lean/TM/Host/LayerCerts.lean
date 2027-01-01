/-
TM.Host.LayerCerts: the host fact hLs of lemma V for the released file, from the joint paper's layer certificates.

The joint paper certifies every layer of the public Qwen3-4B (revision 1cfa9a72...): `Models.Q4S.L<l>.cert :
NetSem2.LayerCertW CertL4B.grp4 Models.Q4S.L<l>.layer (B / 2^K)`, and `Models.Q4C.layers_cert` collects the 36 of them for the list
`Models.Q4C.layers` (Models/Q4C/Final.lean, written by the joint paper's gen_final_n.py). Here: with the host's 36 layers equal to
that list and the host's group map equal to the interface's `grp4`, every host layer meets LayerCertW with the bound
Bd0 = B 2^-K = 10096243459056 / 2^20 (about 9,628,528.08 = 2^23.199), and 0 <= Bd0 <= 9,950,623, the bound lemma V asks for.

The certificates' sources are the archive's (HOST_CERTS_COPIED.sha256); the tensors they were generated from are the stored bytes of
the file's layers 15..50 (0-based; the host's layers 0..35): the generator's sha256 of every tensor equals the file's
TENSORS.sha256 entry (396 of 396).
-/
import Models.Q4C.Final
import TM.Interface

open NetSem NetSem2

namespace TM.Host

/-- the certificates' bound B 2^-K -/
noncomputable def Bd0 : ℝ := (Models.Q4S.B : ℝ) / 2 ^ Models.Q4S.K

theorem Bd0_nonneg : 0 ≤ Bd0 := by
  unfold Bd0
  positivity

theorem Bd0_le : Bd0 ≤ 9950623 := by
  unfold Bd0 Models.Q4S.B Models.Q4S.K
  norm_num

/-- the certificates' group map is the interface's -/
theorem grp4_eq : CertL4B.grp4 = grp4 := by
  funext h
  rfl

/-- **the host fact hLs of lemma V**: a host whose layers are the checkpoint's 36 certified layers and whose group map is the
interface's has every layer meeting LayerCertW with the bound Bd0 -/
theorem hLs_real (host : Net Vq dq Hq Gq mq Fq) (hlay : host.layers = Models.Q4C.layers) (hgrp : host.grp = grp4) :
    ∀ L ∈ host.layers, LayerCertW host.grp L Bd0 := by
  intro L hL
  rw [hlay] at hL
  rw [hgrp, ← grp4_eq]
  exact Models.Q4C.layers_cert L hL

theorem hlen_real (host : Net Vq dq Hq Gq mq Fq) (hlay : host.layers = Models.Q4C.layers) : host.layers.length = 36 := by
  rw [hlay]
  exact Models.Q4C.layers_len

/-- the four host facts of lemma V in one, in the form MainReal takes them -/
theorem hostV_real (host : Net Vq dq Hq Gq mq Fq) (hlay : host.layers = Models.Q4C.layers) (hgrp : host.grp = grp4) :
    ∃ Bd : ℝ, 0 ≤ Bd ∧ Bd ≤ 9950623 ∧ (∀ L ∈ host.layers, LayerCertW host.grp L Bd) ∧ host.layers.length = 36 :=
  ⟨Bd0, Bd0_nonneg, Bd0_le, hLs_real host hlay hgrp, hlen_real host hlay⟩

end TM.Host
