/-
Cert.LayerGap4B (core Lean only; PROPOSAL, not compiled yet): the kernel-runnable GAP check of one verdict for head rows of 2560
entries, beside `Cert.LayerHead4B`.  The sums of a row are exactly those of `CertL.lH` (one pass over the row with the combined field
Q of fnorm and u): the number of entries of size 2^14 or more, the sum of sizes (units 2^-133), W = sum |head fnorm|, and the positive
and negative parts P, N of sum head fnorm u (units 2^-266).  The verdict asks
  for every row: W <= Wm (the largest row size, for the logit bound |z| <= 2^20);
  for the verdict's own row R0: P = Pv, N = Nv, W = Wv;
  for every other row t:  2^40 C0 + n1 (Wv + W_t) + 2^40 (5000 (Nv + P_t) + 100 (Pv + Nv + P_t + N_t)) <= 2^40 5000 (Pv + N_t),
i.e. 5000 (L_v - L_t) - 100 (D_v + D_t) - (n1 / 2^40) (W_v + W_t) >= C0 2^-266 with L = P - N, D = P + N.
With n1 / 2^40 >= 5150 kappa and C0 2^-266 >= 5000 (G + 2^-59) Q+, Q+ >= sqrt((sum u^2 + (d - nnz) kappa^2) / d + 2^-98), the bound
inside `NetSem2.final_logits2` (|logit_t - sigma L_t| <= sigma D_t / 50 + (103/100) sigma kappa W_t + 2^-60, sigma = 2^eZ / rho >= 1 / Q+)
gives logit_R0 - logit_t >= G at the mark (the lemma `final_gap2` still to be stated; its proof is final_logits2's `key` twice).
Data: gen_gap_data.py (Pv, Nv, Wv, C0, n1 per verdict, all rows checked in exact integers in Python).
-/
import Cert.LayerHead

namespace CertL4B

open Cert CertL

/-- the gap verdict on the parts of the sums of row `b` -/
def verG2 (R0 Pv Nv Wv Wm C0 n1 b Bs As Ws Ps Ns : Nat) : Bool :=
  Nat.beq Bs 0 && Nat.ble As (2 ^ 153) && Nat.ble Ws Wm &&
    (if b = R0 then Nat.beq Ps Pv && Nat.beq Ns Nv && Nat.beq Ws Wv
     else Nat.ble (2 ^ 40 * C0 + n1 * (Wv + Ws) + 2 ^ 40 * (5000 * (Nv + Ps) + 100 * (Pv + Nv + Ps + Ns))) (2 ^ 40 * (5000 * (Pv + Ns))))

/-- the gap verdict on the sums `r` of row `b` (fields 2^512 apart, as in `CertL.verH`) -/
def verG (R0 Pv Nv Wv Wm C0 n1 b r : Nat) : Bool :=
  verG2 R0 Pv Nv Wv Wm C0 n1 b (r % 2 ^ 512) (r / 2 ^ 512 % 2 ^ 512) (r / 2 ^ 1024 % 2 ^ 512) (r / 2 ^ 1536 % 2 ^ 512) (r / 2 ^ 2048)

/-- the gap test of head row number `b` (2560 entries) -/
def pG4 (R0 Pv Nv Wv Wm C0 n1 Q b P : Nat) : Bool := verG R0 Pv Nv Wv Wm C0 n1 b (cs lH 16 32 10 P Q)

/-- the sum of the squares of the mark vector stored in Q (its sizes |u_c| sit in bits 16..30 of field c), for the first n fields -/
def usq (Q : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => usq Q c + (fw 32 Q c / 65536 % 65536 % 32768) ^ 2

end CertL4B
