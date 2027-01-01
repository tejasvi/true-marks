/- TM.Parse.Slot.Inst9a: layer 9 data checks, part a (masks, query, value/o rows, table). -/
import TM.Parse.Slot.SFast
import TM.Parse.Chk.L09
import TM.Parse.Q1


set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot.Inst9

open Cert TM TM.Parse TM.Parse.Slot Models.Qwen3_4B TM.Gen

def HM : Nat := 0x7a8002e41000200000400010002c81050000c00024180489040244002100000db0200000021b20320c86018480a8940a88a0e4000420400800202180300441580b0200e800400810202004010020e040808104014010002ca800080401400c830015441200104001003140060000200c0c0104a201081040292004890000080548048220300080001a0c003254000a0003809800404608014201424028401330a400281000a109510021800850a8884400010013c845840501020001545000080010080414a5a81961214941880000800000b554010a20548321810004920500c0a2018900032011020602240000402040080800002000c42000104100802100400ca00100280208180100070013082400c2000201110cc01244404020860481000608090c0c00220100c18020221004040000e186400380000000000100000
def NM : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def UHM : Nat := 0x3fffffffffffffffc00000003fffffffffffffffc00000003fffffffffffffffc00000003fffffffffffffffc00000003fffffffffffffffc00000003fffffffffffffffc00000003fffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def TMk : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem hHM : HM = maskOf (hcols Data.L09.B) := by decide +kernel
theorem hNM : nonAncMask Data.L09.B.u = NM := by decide +kernel
theorem hUHM : UHM = upHcMask HM Data.L09.B.u := by decide +kernel
theorem hTM : TMk = maskOf (featL9.map (·.1)) := by decide +kernel

theorem qh0 : QH Data.L09.B 7 0 = true := by decide +kernel
theorem qh1 : QH Data.L09.B 7 1 = true := by decide +kernel
theorem qh2 : QH Data.L09.B 7 2 = true := by decide +kernel
theorem qh3 : QH Data.L09.B 7 3 = true := by decide +kernel
theorem qh4 : QH Data.L09.B 7 4 = true := by decide +kernel
theorem qh5 : QH Data.L09.B 7 5 = true := by decide +kernel
theorem qh6 : QH Data.L09.B 7 6 = true := by decide +kernel
theorem qr : QR Data.L09.B 7 = true := by decide +kernel
theorem qs : QS 7 = true := by decide +kernel
theorem qn : (List.range 128).all (fun f => Data.L09.B.qn.getD f 0 == Q1.qnL.getD f 0) = true := by decide +kernel

theorem queryData : QueryData Data.L09.B 7 := by
  refine ⟨fun h hh => ?_, qr, qs, fun f hf => ?_⟩
  · interval_cases h
    · exact qh0
    · exact qh1
    · exact qh2
    · exact qh3
    · exact qh4
    · exact qh5
    · exact qh6
  · have := List.all_eq_true.mp qn f (List.mem_range.mpr hf)
    simpa using this

theorem vr : VRc Data.L09.B = true := by decide +kernel
theorem orow : ORc Data.L09.B = true := by decide +kernel
theorem tq : Data.L09.B.v.all (fun r => r.rest.all fun e => Nat.ble 98 (fld TM.Parse.tqZ e.1 / 128 % 256)) = true := by
  decide +kernel
theorem copyData : CopyData Data.L09.B := ⟨vr, orow, sortedI_nodup Chk.L09.s_o, sortedI_nodup Chk.L09.s_v, tq⟩

theorem hcv : (hcols Data.L09.B).all (fun c => fld vq c % 32768 == 0) = true := by decide +kernel
theorem hca : (hcols Data.L09.B).all (fun c => !(anc.contains c)) = true := by decide +kernel
theorem hall : (hcols Data.L09.B).all (fun c => (Data.L09.B.dn.find? (fun r => r.i == c)).isSome) = true := by decide +kernel
theorem tsorted : sortedU featL9 = true := by decide +kernel
theorem tmark : featL9.all (fun e => e.2.2 != Q4.markId) = true := by decide +kernel

end TM.Parse.Slot.Inst9
