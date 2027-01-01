/-
TM.Parse.Chk.L09: the block conditions of layer 9 (TM.Parse.Data.L09), checked chunk by chunk by the kernel (one run per
chunk of rows, so that memory stays small), against the generalized check (TM.Gen.BlockX, q and k rows up to
2^24), and BlockOKX relative to the table certificate's veto, half its margin, and the thresholds tqZ.
-/
import TM.Parse.Data.L09
import TM.Parse.Veto
import TM.Parse.Rows
import TM.Parse.BlockChunk

open NetSem NetSem2

namespace TM.Parse.Chk.L09

open TM.Parse Cert Models.Qwen3_4B TM.Gen

theorem s_q : sortedI Data.L09.B.q = true := by decide +kernel
theorem s_k : sortedI Data.L09.B.k = true := by decide +kernel
theorem s_v : sortedI Data.L09.B.v = true := by decide +kernel
theorem s_o : sortedI Data.L09.B.o = true := by decide +kernel
theorem s_g : sortedI Data.L09.B.g = true := by decide +kernel
theorem s_u : sortedI Data.L09.B.u = true := by decide +kernel
theorem s_dn : sortedI Data.L09.B.dn = true := by decide +kernel

theorem h_q_0 : Data.L09.q_0.all (qkRow 224448 ksAll 24) = true := by decide +kernel
theorem h_q_1 : Data.L09.q_1.all (qkRow 224448 ksAll 24) = true := by decide +kernel
theorem h_q_2 : Data.L09.q_2.all (qkRow 224448 ksAll 24) = true := by decide +kernel
theorem all_q : Data.L09.B.q.all (qkRow 224448 ksAll 24) = true := by
  show Data.L09.q.all (qkRow 224448 ksAll 24) = true
  simp only [Data.L09.q, List.all_append, h_q_0, h_q_1, h_q_2, Bool.and_self, Bool.true_and]

theorem h_k_0 : Data.L09.k_0.all (qkRow 224448 ksAll 24) = true := by decide +kernel
theorem h_k_1 : Data.L09.k_1.all (qkRow 224448 ksAll 24) = true := by decide +kernel
theorem all_k : Data.L09.B.k.all (qkRow 224448 ksAll 24) = true := by
  show Data.L09.k.all (qkRow 224448 ksAll 24) = true
  simp only [Data.L09.k, List.all_append, h_k_0, h_k_1, Bool.and_self, Bool.true_and]

theorem h_v_0 : Data.L09.v_0.all (vRow 224448 2560 Data.L09.B.bN Data.L09.B.bD ksAll) = true := by decide +kernel
theorem all_v : Data.L09.B.v.all (vRow 224448 2560 Data.L09.B.bN Data.L09.B.bD ksAll) = true := by
  show Data.L09.v.all (vRow 224448 2560 Data.L09.B.bN Data.L09.B.bD ksAll) = true
  simp only [Data.L09.v, List.all_append, h_v_0, Bool.and_self, Bool.true_and]

theorem h_o_0 : Data.L09.o_0.all (oRow Data.L09.B 224448 tqZ ksAll) = true := by decide +kernel
theorem h_o_1 : Data.L09.o_1.all (oRow Data.L09.B 224448 tqZ ksAll) = true := by decide +kernel
theorem h_o_2 : Data.L09.o_2.all (oRow Data.L09.B 224448 tqZ ksAll) = true := by decide +kernel
theorem all_o : Data.L09.B.o.all (oRow Data.L09.B 224448 tqZ ksAll) = true := by
  show Data.L09.o.all (oRow Data.L09.B 224448 tqZ ksAll) = true
  simp only [Data.L09.o, List.all_append, h_o_0, h_o_1, h_o_2, Bool.and_self, Bool.true_and]

theorem h_g_0 : Data.L09.g_0.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_1 : Data.L09.g_1.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_2 : Data.L09.g_2.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_3 : Data.L09.g_3.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_4 : Data.L09.g_4.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_5 : Data.L09.g_5.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_6 : Data.L09.g_6.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_7 : Data.L09.g_7.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_8 : Data.L09.g_8.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_9 : Data.L09.g_9.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_10 : Data.L09.g_10.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_11 : Data.L09.g_11.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_12 : Data.L09.g_12.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_13 : Data.L09.g_13.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_14 : Data.L09.g_14.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_15 : Data.L09.g_15.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_16 : Data.L09.g_16.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_17 : Data.L09.g_17.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_18 : Data.L09.g_18.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_19 : Data.L09.g_19.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem h_g_20 : Data.L09.g_20.all (gRow 224448 2560 Kh 64 ksAll) = true := by decide +kernel
theorem all_g : Data.L09.B.g.all (gRow 224448 2560 Kh 64 ksAll) = true := by
  show Data.L09.g.all (gRow 224448 2560 Kh 64 ksAll) = true
  simp only [Data.L09.g, List.all_append, h_g_0, h_g_1, h_g_2, h_g_3, h_g_4, h_g_5, h_g_6, h_g_7, h_g_8, h_g_9, h_g_10, h_g_11, h_g_12, h_g_13, h_g_14, h_g_15, h_g_16, h_g_17, h_g_18, h_g_19, h_g_20, Bool.and_self, Bool.true_and]

theorem h_u_0 : Data.L09.u_0.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_1 : Data.L09.u_1.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_2 : Data.L09.u_2.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_3 : Data.L09.u_3.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_4 : Data.L09.u_4.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_5 : Data.L09.u_5.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_6 : Data.L09.u_6.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_7 : Data.L09.u_7.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_8 : Data.L09.u_8.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_9 : Data.L09.u_9.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_10 : Data.L09.u_10.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_11 : Data.L09.u_11.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_12 : Data.L09.u_12.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_13 : Data.L09.u_13.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_14 : Data.L09.u_14.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_15 : Data.L09.u_15.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_16 : Data.L09.u_16.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_17 : Data.L09.u_17.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_18 : Data.L09.u_18.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_19 : Data.L09.u_19.all (uRow 224448 ksAll) = true := by decide +kernel
theorem h_u_20 : Data.L09.u_20.all (uRow 224448 ksAll) = true := by decide +kernel
theorem all_u : Data.L09.B.u.all (uRow 224448 ksAll) = true := by
  show Data.L09.u.all (uRow 224448 ksAll) = true
  simp only [Data.L09.u, List.all_append, h_u_0, h_u_1, h_u_2, h_u_3, h_u_4, h_u_5, h_u_6, h_u_7, h_u_8, h_u_9, h_u_10, h_u_11, h_u_12, h_u_13, h_u_14, h_u_15, h_u_16, h_u_17, h_u_18, h_u_19, h_u_20, Bool.and_self, Bool.true_and]

theorem h_dn_0 : Data.L09.dn_0.all (dnRow ksAll) = true := by decide +kernel
theorem h_dn_1 : Data.L09.dn_1.all (dnRow ksAll) = true := by decide +kernel
theorem h_dn_2 : Data.L09.dn_2.all (dnRow ksAll) = true := by decide +kernel
theorem h_dn_3 : Data.L09.dn_3.all (dnRow ksAll) = true := by decide +kernel
theorem h_dn_4 : Data.L09.dn_4.all (dnRow ksAll) = true := by decide +kernel
theorem all_dn : Data.L09.B.dn.all (dnRow ksAll) = true := by
  show Data.L09.dn.all (dnRow ksAll) = true
  simp only [Data.L09.dn, List.all_append, h_dn_0, h_dn_1, h_dn_2, h_dn_3, h_dn_4, Bool.and_self, Bool.true_and]

theorem fast : fastChkX Data.L09.B tqZ 2560 Kh 64 224448 ksAll 24 = true :=
  fastChkX_of_rows (by decide) s_q s_k s_v s_o s_g s_u s_dn all_q all_k all_v all_o all_g all_u all_dn
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

theorem chk : blockChkBX Data.L09.B vq tqZ 2560 Kh 64 12 24 = true := fastChkX_sound fast vsum12 veto_ks

theorem block_ok {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hdsz : Sz2 Ns 2560) (hmsz : Sz2 Ns (2 * 64))
    (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64)) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) :
    BlockOKX Ws Ns (layerOf Data.L09.B vq 2560 32 8 64 9728) ((Data.L09.B.bN : ℝ) / Data.L09.B.bD) (vecV vq 2560)
      ((Kh : ℝ) / 2 ^ 64) (rowE tqZ 2560) 24 :=
  blockOK_of_chkX chk (by decide) (by decide) hdsz hmsz (by decide) hsq hsk hso hsg hsd

end TM.Parse.Chk.L09
