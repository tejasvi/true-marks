/-
Cert.GapMain4B (true-marks): the verdict gap of a stored head, end to end.  If every row of the stored head passes the
gap check `pG4` with constants R0, Pv, Nv, Wv, C0, n1 (`gap_sound4`), the numbers C0, n1, Qp, kappa meet three inequalities between
real numbers (decided per verdict by norm_num), and a network has this head and final norm and the 36 certified original layers,
then at every mark where the stream entering the original layers holds `u * 2^eZ` (Held, u stored in Q) the logit of R0 leads every
other logit by at least Gp (`verdict_gap4`).
-/
import Cert.LayerGapSound4B

open scoped BigOperators
open B16 NetSem NetSem2

namespace CertL4B

open Cert CertL

theorem usq_range (Q : Nat) : ∀ n, (∑ c ∈ Finset.range n, ((fw 32 Q c / 65536 % 65536 % 32768 : ℕ) : ℝ) ^ 2) = (usq Q n : ℝ)
  | 0 => by simp [usq]
  | n + 1 => by rw [Finset.sum_range_succ, usq_range Q n, usq]; push_cast; ring

theorem usq_spec (Q : Nat) : (∑ c : Fin 2560, ((uOf4 Q c : ℤ) : ℝ) ^ 2) = (usq Q 2560 : ℝ) := by
  have e : ∀ c : Fin 2560, ((uOf4 Q c : ℤ) : ℝ) ^ 2 =
      (fun c => ((fw 32 Q c / 65536 % 65536 % 32768 : ℕ) : ℝ) ^ 2) c.val := by
    intro c
    show ((udec (fw 32 Q c.val / 65536 % 65536) : ℤ) : ℝ) ^ 2 = ((fw 32 Q c.val / 65536 % 65536 % 32768 : ℕ) : ℝ) ^ 2
    unfold udec
    split_ifs
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, neg_sq, Int.cast_natCast]
  rw [Finset.sum_congr rfl fun c _ => e c,
    Fin.sum_univ_eq_sum_range (fun c => ((fw 32 Q c / 65536 % 65536 % 32768 : ℕ) : ℝ) ^ 2) 2560, usq_range]

/-- the per-row inequality of the check gives the one of `final_gap2` -/
theorem gap_of_check {Lv Lt Dv Dt Wv Wt C0r n1r κ Qp Gp : ℝ} (hW : 0 ≤ Wv + Wt)
    (h : C0r ≤ 5000 * (Lv - Lt) - 100 * (Dv + Dt) - n1r * (Wv + Wt))
    (hC0 : 5000 * ((Gp + (2:ℝ) ^ (-59:ℤ)) * Qp) ≤ C0r) (hn1 : 5150 * κ ≤ n1r) :
    (Gp + (2:ℝ) ^ (-59:ℤ)) * Qp ≤ Lv - Lt - (Dv + Dt) / 50 - 103 / 100 * κ * (Wv + Wt) := by
  have h1 := mul_le_mul_of_nonneg_right hn1 hW
  have key : 5000 * ((Gp + (2:ℝ) ^ (-59:ℤ)) * Qp) ≤ 5000 * (Lv - Lt - (Dv + Dt) / 50 - 103 / 100 * κ * (Wv + Wt)) := by
    have e : 5000 * (Lv - Lt - (Dv + Dt) / 50 - 103 / 100 * κ * (Wv + Wt)) =
        5000 * (Lv - Lt) - 100 * (Dv + Dt) - 5150 * κ * (Wv + Wt) := by ring
    rw [e]
    calc 5000 * ((Gp + (2:ℝ) ^ (-59:ℤ)) * Qp) ≤ C0r := hC0
      _ ≤ 5000 * (Lv - Lt) - 100 * (Dv + Dt) - n1r * (Wv + Wt) := h
      _ ≤ 5000 * (Lv - Lt) - 100 * (Dv + Dt) - 5150 * κ * (Wv + Wt) := by linarith
  exact le_of_mul_le_mul_left key (by norm_num)

/-- **The verdict gap of a stored head**, after the 36 original layers. -/
theorem verdict_gap4 {K : Kernel} {eps : ℝ} {m Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {H G F : ℕ}
    (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (N : Net 151936 2560 H G m F)
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin 2560)) (hsk : Sh2 Ws (Fin G × HD m) (Fin 2560)) (hso : Sh2 Ws (Fin 2560) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin F)) (hhd : Sh2 Ws (Fin 151936) (Fin 2560))
    {Bd Bmax : ℝ} (hB0 : 0 ≤ Bd) (hB : Bd ≤ Bmax) (hLs : ∀ L ∈ N.layers, LayerCertW N.grp L Bd) (hlen : N.layers.length = 36)
    {R0 Pv Nv Wv Wm C0 n1 FN Q : Nat} {HC : List (List Nat)} (hV : 151936 ≤ 128 * HC.length)
    (hH : AllIdx (fun k L => allIx (pG4 R0 Pv Nv Wv Wm C0 n1 Q) (128 * k) L = true ∧ min 128 (151936 - 128 * k) ≤ L.length) 0 HC)
    (hF : vecOkC 136 10 FN = true) (hQ : qOk FN Q 2560 = true) (hR : R0 < 151936)
    (hhead : N.head = headOf4 HC) (hfn : N.fnorm = fnOf4 FN)
    {eZ : ℤ} {umax Ymax κ Qp Gp : ℝ} (h0u : 0 ≤ umax)
    (n0 : 0 ≤ eZ) (n1' : Bmax ≤ 2 ^ 90) (n2 : Bmax * 1024 ≤ (2:ℝ) ^ eZ)
    (n3 : 4 / 3 * (umax * (2:ℝ) ^ eZ + 2 ^ 20 + 72 * (Bmax + 1)) ≤ 2 ^ 56)
    (n4 : 4 / 3 * (Ymax + 72 * (Bmax + 1)) ≤ 256 * (2:ℝ) ^ eZ)
    (hκ : 4 / 3 * (Ymax + 72 * (Bmax + 1)) / (2:ℝ) ^ eZ ≤ κ) (hQp : 0 < Qp)
    (hQ2 : (usq Q 2560 : ℝ) / 2560 + κ ^ 2 + 1 / ((2:ℝ) ^ eZ) ^ 2 ≤ Qp ^ 2) (hG0 : 0 ≤ Gp)
    (hC0 : 5000 * ((Gp + (2:ℝ) ^ (-59:ℤ)) * Qp) ≤ (C0 : ℝ) * (2:ℝ) ^ (-266:ℤ)) (hn1 : 5150 * κ ≤ (n1 : ℝ) / 2 ^ 40)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T) (hT : T ≤ Tmax) {Y : ℝ} (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax)
    (hHeld : Held x p (uOf4 Q) eZ (umax * (2:ℝ) ^ eZ + 2 ^ 20) Y) (t : Fin 151936) (ht : t ≠ ⟨R0, hR⟩) :
    Gp ≤ (K.tail N x p ⟨R0, hR⟩).val - (K.tail N x p t).val := by
  obtain ⟨hOK, -, hrow⟩ := gap_sound4 hV hH hF hQ hR
  have hA : HeadOK2 N.head N.fnorm := by rw [hhead, hfn]; exact hOK
  have hQ' : (∑ c, ((uOf4 Q c : ℤ) : ℝ) ^ 2) / ((2560 : ℕ) : ℝ) + κ ^ 2 + 1 / ((2:ℝ) ^ eZ) ^ 2 ≤ Qp ^ 2 := by
    rw [usq_spec]; push_cast; exact hQ2
  refine survive_gap4 hK heps heps1 N hd hm hm2 hsq hsk hso hsg hsd hhd hB0 hB hLs hlen (u_bound4 hQ) h0u n0 n1' n2 n3 n4 hA
    hκ hQp hQ' hG0 (fun t' ht' => ?_) x p hT hY0 hY hHeld t ht
  rw [hhead, hfn]
  have hW : 0 ≤ (∑ c, |(headOf4 HC ⟨R0, hR⟩ c).val * (fnOf4 FN c).val|) + (∑ c, |(headOf4 HC t' c).val * (fnOf4 FN c).val|) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact gap_of_check hW (hrow t' ht') hC0 hn1

/-- **The verdict of a stored head is decided**, after the 36 original layers: every logit is finite and at most 2^20 in size, and
the logit of R0 leads every other logit by at least Gp (the form of `Decides` in the statement). -/
theorem verdict_decides4 {K : Kernel} {eps : ℝ} {m Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {H G F : ℕ}
    (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (N : Net 151936 2560 H G m F)
    (hd : Sz2 Ns 2560) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin 2560)) (hsk : Sh2 Ws (Fin G × HD m) (Fin 2560)) (hso : Sh2 Ws (Fin 2560) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin F)) (hhd : Sh2 Ws (Fin 151936) (Fin 2560))
    {Bd Bmax : ℝ} (hB0 : 0 ≤ Bd) (hB : Bd ≤ Bmax) (hLs : ∀ L ∈ N.layers, LayerCertW N.grp L Bd) (hlen : N.layers.length = 36)
    {R0 Pv Nv Wv Wm C0 n1 FN Q : Nat} {HC : List (List Nat)} (hV : 151936 ≤ 128 * HC.length)
    (hH : AllIdx (fun k L => allIx (pG4 R0 Pv Nv Wv Wm C0 n1 Q) (128 * k) L = true ∧ min 128 (151936 - 128 * k) ≤ L.length) 0 HC)
    (hF : vecOkC 136 10 FN = true) (hQ : qOk FN Q 2560 = true) (hR : R0 < 151936)
    (hhead : N.head = headOf4 HC) (hfn : N.fnorm = fnOf4 FN)
    {eZ : ℤ} {umax Ymax κ Qp Gp : ℝ} (h0u : 0 ≤ umax)
    (n0 : 0 ≤ eZ) (n1' : Bmax ≤ 2 ^ 90) (n2 : Bmax * 1024 ≤ (2:ℝ) ^ eZ)
    (n3 : 4 / 3 * (umax * (2:ℝ) ^ eZ + 2 ^ 20 + 72 * (Bmax + 1)) ≤ 2 ^ 56)
    (n4 : 4 / 3 * (Ymax + 72 * (Bmax + 1)) ≤ 256 * (2:ℝ) ^ eZ)
    (hκ : 4 / 3 * (Ymax + 72 * (Bmax + 1)) / (2:ℝ) ^ eZ ≤ κ) (hQp : 0 < Qp)
    (hQ2 : (usq Q 2560 : ℝ) / 2560 + κ ^ 2 + 1 / ((2:ℝ) ^ eZ) ^ 2 ≤ Qp ^ 2) (hG0 : 0 ≤ Gp)
    (hC0 : 5000 * ((Gp + (2:ℝ) ^ (-59:ℤ)) * Qp) ≤ (C0 : ℝ) * (2:ℝ) ^ (-266:ℤ)) (hn1 : 5150 * κ ≤ (n1 : ℝ) / 2 ^ 40)
    (hus : (2560 : ℝ) ≤ (usq Q 2560 : ℝ))
    (hsmall : (256 * 51 / 50 + 103 / 100 * κ) * ((Wm : ℝ) * (2:ℝ) ^ (-266:ℤ)) + (2:ℝ) ^ (-60:ℤ) ≤ 2 ^ 20)
    {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T) (hT : T ≤ Tmax) {Y : ℝ} (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax)
    (hHeld : Held x p (uOf4 Q) eZ (umax * (2:ℝ) ^ eZ + 2 ^ 20) Y) :
    (∀ t, (K.tail N x p t).fin ∧ |(K.tail N x p t).val| ≤ 2 ^ 20) ∧
      ∀ t, t ≠ ⟨R0, hR⟩ → (K.tail N x p t).val + Gp ≤ (K.tail N x p ⟨R0, hR⟩).val := by
  obtain ⟨hOK, hWm, hrow⟩ := gap_sound4 hV hH hF hQ hR
  have hA : HeadOK2 N.head N.fnorm := by rw [hhead, hfn]; exact hOK
  have hQ' : (∑ c, ((uOf4 Q c : ℤ) : ℝ) ^ 2) / ((2560 : ℕ) : ℝ) + κ ^ 2 + 1 / ((2:ℝ) ^ eZ) ^ 2 ≤ Qp ^ 2 := by
    rw [usq_spec]; push_cast; exact hQ2
  have hus' : ((2560 : ℕ) : ℝ) ≤ ∑ c, ((uOf4 Q c : ℤ) : ℝ) ^ 2 := by rw [usq_spec]; push_cast; exact hus
  have hWr : ∀ t, ∑ c, |(N.head t c).val * (N.fnorm c).val| ≤ (Wm : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
    rw [hhead, hfn]; exact hWm
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · obtain ⟨hf, hb⟩ := survive_small4 hK heps heps1 N hd hm hm2 hsq hsk hso hsg hsd hhd hB0 hB hLs hlen (u_bound4 hQ) h0u n0 n1' n2
      n3 n4 hA hκ (by norm_num) hus' hWr x p hT hY0 hY hHeld t
    exact ⟨hf, hb.trans hsmall⟩
  · have hg := verdict_gap4 hK heps heps1 N hd hm hm2 hsq hsk hso hsg hsd hhd hB0 hB hLs hlen hV hH hF hQ hR hhead hfn h0u n0 n1' n2
      n3 n4 hκ hQp hQ2 hG0 hC0 hn1 x p hT hY0 hY hHeld t ht
    linarith

end CertL4B
