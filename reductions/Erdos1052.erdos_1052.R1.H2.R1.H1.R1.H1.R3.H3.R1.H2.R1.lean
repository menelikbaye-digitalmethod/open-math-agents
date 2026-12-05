import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1
import Mathlib

/-! In the sole repeated 3 case, isolate exact dyadic level twelve from levels at least sixteen. Two independent shift collisions remove levels thirteen and fourteen. At level twelve, 44 odd-multiplier classes are impossible and the fixed odd cofactor must be squarefree composite. The previously known dyadic exclusions are from the parallel exponent_multiple_4096 and five_scales reduction. The prime balance and its consequences are from the imported core. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 16 ^ f → (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e) = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    show (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v f b (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem residue_div (v f b e : ℕ) (hv : 1<v) (lt : e < 16^f)
    (cert : (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e)=v-1) : v ∣ 1+b^e := by
  have h := (powMod_eq v f b e lt).symm.trans cert
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,h,Nat.mod_eq_of_lt hv,show 1+(v-1)=v by omega,Nat.mod_self]

private theorem next_divisor {d e : ℕ} (pos : 0<d) (hd : d∣e) (h : e%(2*d)≠d) : 2*d∣e := by
  obtain ⟨u,hu⟩ := hd
  rcases Nat.even_or_odd u with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨k,by rw [hu,hk]; ring⟩
  · exfalso
    apply h
    rw [show e=d+(2*d)*k by rw [hu,hk]; ring,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

private lemma prime_divisor_in_list {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hd : p ∣ (fs.map fun f => f.1 ^ f.2).prod) : ∃ f ∈ fs, p ∣ f.1 := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hp.dvd_of_dvd_pow h⟩
    · obtain ⟨g, hg, hpg⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hpg⟩

private lemma certify_prime (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (product : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (verify : ∀ f ∈ fs, f.1.Prime ∧ a ^ ((p - 1) / f.1) ≠ 1)
    (full_power : a ^ (p - 1) = 1) : p.Prime := by
  refine lucas_primality p a full_power ?_
  intro q hq hdiv
  rw [← product] at hdiv
  obtain ⟨f, hfs, hqf⟩ := prime_divisor_in_list hq fs hdiv
  obtain ⟨hf, hpower⟩ := verify f hfs
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hqf]
  exact hpower

private theorem lucas_checked (p g f : ℕ) (fs : List (ℕ × ℕ))
    (hp : 1 < p) (lt : p < 16^f) (fac : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (pp : ∀ w ∈ fs, w.1.Prime)
    (checked : let value := fun e : ℕ => (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * g ^ (e₂ % 16) % p) f e)
               value (p-1) = 1 ∧ ∀ w ∈ fs, value ((p-1)/w.1) ≠ 1) : p.Prime := by
  let value := fun e : ℕ => (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * g ^ (e₂ % 16) % p) f e)
  change value (p-1) = 1 ∧ ∀ w ∈ fs, value ((p-1)/w.1) ≠ 1 at checked
  have power (e : ℕ) (he : e < 16^f) : ((g : ZMod p)^e = 1) ↔ value e = 1 := by
    rw [show value e = g ^ e % p from powMod_eq p f g e he]
    simpa only [Nat.cast_pow,Nat.cast_one,Nat.mod_eq_of_lt hp] using
      ZMod.natCast_eq_natCast_iff' (g^e) 1 p
  apply certify_prime p (g : ZMod p) fs fac
  · intro w hw
    exact ⟨pp w hw,fun bad => checked.2 w hw ((power _
      ((Nat.div_le_self _ _).trans_lt ((Nat.sub_le p 1).trans_lt lt))).mp bad)⟩
  · exact (power _ ((Nat.sub_le p 1).trans_lt lt)).mpr checked.1


set_option maxRecDepth 8192 in
private theorem primeCert21523361 : Nat.Prime 21523361 := by
  refine lucas_checked 21523361 6 7 [(2, 5), (5, 1), (17, 1), (41, 1), (193, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 41)
  · exact (by norm_num : Nat.Prime 193)

set_option maxRecDepth 8192 in
private theorem primeCert1716841910146256242328924544641 : Nat.Prime 1716841910146256242328924544641 := by
  refine lucas_checked 1716841910146256242328924544641 6 26 [(2, 7), (5, 1), (17, 1), (41, 1), (193, 1), (21523361, 1), (926510094425921, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 41)
  · exact (by norm_num : Nat.Prime 193)
  · exact primeCert21523361
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_926510094425921

set_option maxRecDepth 8192 in
private theorem primeCert275201 : Nat.Prime 275201 := by
  refine lucas_checked 275201 6 5 [(2, 8), (5, 2), (43, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 43)

set_option maxRecDepth 8192 in
private theorem primeCert22320686081 : Nat.Prime 22320686081 := by
  refine lucas_checked 22320686081 6 9 [(2, 10), (5, 1), (7, 1), (11, 2), (5147, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 5147)

set_option maxRecDepth 8192 in
private theorem primeCert134382593 : Nat.Prime 134382593 := by
  refine lucas_checked 134382593 5 7 [(2, 10), (19, 1), (6907, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 6907)

set_option maxRecDepth 8192 in
private theorem primeCert100543631 : Nat.Prime 100543631 := by
  refine lucas_checked 100543631 13 7 [(2, 1), (5, 1), (11, 1), (19, 1), (73, 1), (659, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 73)
  · exact (by norm_num : Nat.Prime 659)

set_option maxRecDepth 8192 in
private theorem primeCert790529 : Nat.Prime 790529 := by
  refine lucas_checked 790529 6 5 [(2, 12), (193, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 193)

set_option maxRecDepth 8192 in
private theorem primeCert1490171 : Nat.Prime 1490171 := by
  refine lucas_checked 1490171 6 6 [(2, 1), (5, 1), (11, 1), (19, 1), (23, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 23)
  · exact (by norm_num : Nat.Prime 31)

set_option maxRecDepth 8192 in
private theorem primeCert8468256208273409 : Nat.Prime 8468256208273409 := by
  refine lucas_checked 8468256208273409 6 14 [(2, 14), (151, 1), (2297, 1), (1490171, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 151)
  · exact (by norm_num : Nat.Prime 2297)
  · exact primeCert1490171

set_option maxRecDepth 8192 in
private theorem primeCert32686081 : Nat.Prime 32686081 := by
  refine lucas_checked 32686081 22 7 [(2, 14), (3, 1), (5, 1), (7, 1), (19, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 19)

set_option maxRecDepth 8192 in
private theorem primeCert277213 : Nat.Prime 277213 := by
  refine lucas_checked 277213 2 5 [(2, 2), (3, 1), (13, 1), (1777, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 1777)

set_option maxRecDepth 8192 in
private theorem primeCert83449983817 : Nat.Prime 83449983817 := by
  refine lucas_checked 83449983817 5 10 [(2, 3), (3, 2), (37, 1), (113, 1), (277213, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 113)
  · exact primeCert277213

set_option maxRecDepth 8192 in
private theorem primeCert500699902903 : Nat.Prime 500699902903 := by
  refine lucas_checked 500699902903 3 10 [(2, 1), (3, 1), (83449983817, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact primeCert83449983817

set_option maxRecDepth 8192 in
private theorem primeCert303547 : Nat.Prime 303547 := by
  refine lucas_checked 303547 2 5 [(2, 1), (3, 1), (50591, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 50591)

set_option maxRecDepth 8192 in
private theorem primeCert898680034013 : Nat.Prime 898680034013 := by
  refine lucas_checked 898680034013 2 10 [(2, 2), (67, 1), (11047, 1), (303547, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 67)
  · exact (by norm_num : Nat.Prime 11047)
  · exact primeCert303547

set_option maxRecDepth 8192 in
private theorem primeCert1797360068027 : Nat.Prime 1797360068027 := by
  refine lucas_checked 1797360068027 2 11 [(2, 1), (898680034013, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact primeCert898680034013

set_option maxRecDepth 8192 in
private theorem primeCert7814629721992554719390301061121 : Nat.Prime 7814629721992554719390301061121 := by
  refine lucas_checked 7814629721992554719390301061121 6 26 [(2, 15), (5, 1), (53, 1), (500699902903, 1), (1797360068027, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 53)
  · exact primeCert500699902903
  · exact primeCert1797360068027

set_option maxRecDepth 8192 in
private theorem primeCert691721 : Nat.Prime 691721 := by
  refine lucas_checked 691721 3 5 [(2, 3), (5, 1), (17293, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 17293)

set_option maxRecDepth 8192 in
private theorem primeCert6303503 : Nat.Prime 6303503 := by
  refine lucas_checked 6303503 5 6 [(2, 1), (53, 1), (59467, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 53)
  · exact (by norm_num : Nat.Prime 59467)

set_option maxRecDepth 8192 in
private theorem primeCert11341367 : Nat.Prime 11341367 := by
  refine lucas_checked 11341367 7 6 [(2, 1), (19, 1), (157, 1), (1901, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 157)
  · exact (by norm_num : Nat.Prime 1901)

set_option maxRecDepth 8192 in
private theorem primeCert395610960829107138569 : Nat.Prime 395610960829107138569 := by
  refine lucas_checked 395610960829107138569 3 18 [(2, 3), (691721, 1), (6303503, 1), (11341367, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact primeCert691721
  · exact primeCert6303503
  · exact primeCert11341367

set_option maxRecDepth 8192 in
private theorem primeCert4049471 : Nat.Prime 4049471 := by
  refine lucas_checked 4049471 17 6 [(2, 1), (5, 1), (19, 1), (21313, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 21313)

set_option maxRecDepth 8192 in
private theorem primeCert1376257 : Nat.Prime 1376257 := by
  refine lucas_checked 1376257 5 6 [(2, 16), (3, 1), (7, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)

set_option maxRecDepth 8192 in
private theorem primeCert786433 : Nat.Prime 786433 := by
  refine lucas_checked 786433 10 5 [(2, 18), (3, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)

set_option maxRecDepth 8192 in
private theorem primeCert57901057 : Nat.Prime 57901057 := by
  refine lucas_checked 57901057 10 7 [(2, 15), (3, 1), (19, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 31)

set_option maxRecDepth 8192 in
private theorem primeCert188417 : Nat.Prime 188417 := by
  refine lucas_checked 188417 3 5 [(2, 13), (23, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 23)

set_option maxRecDepth 8192 in
private theorem primeCert45457409 : Nat.Prime 45457409 := by
  refine lucas_checked 45457409 6 7 [(2, 13), (31, 1), (179, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 31)
  · exact (by norm_num : Nat.Prime 179)

set_option maxRecDepth 8192 in
private theorem primeCert150945793 : Nat.Prime 150945793 := by
  refine lucas_checked 150945793 7 7 [(2, 14), (3, 1), (37, 1), (83, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 83)

set_option maxRecDepth 8192 in
private theorem primeCert75472897 : Nat.Prime 75472897 := by
  refine lucas_checked 75472897 5 7 [(2, 13), (3, 1), (37, 1), (83, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 83)

set_option maxRecDepth 8192 in
private theorem primeCert31703041 : Nat.Prime 31703041 := by
  refine lucas_checked 31703041 13 7 [(2, 14), (3, 2), (5, 1), (43, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 43)

set_option maxRecDepth 8192 in
private theorem primeCert87785473 : Nat.Prime 87785473 := by
  refine lucas_checked 87785473 5 7 [(2, 15), (3, 1), (19, 1), (47, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 47)

set_option maxRecDepth 8192 in
private theorem primeCert6270391 : Nat.Prime 6270391 := by
  refine lucas_checked 6270391 7 6 [(2, 1), (3, 2), (5, 1), (7, 1), (37, 1), (269, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 269)

set_option maxRecDepth 8192 in
private theorem primeCert783799 : Nat.Prime 783799 := by
  refine lucas_checked 783799 3 5 [(2, 1), (3, 1), (130633, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 130633)

set_option maxRecDepth 8192 in
private theorem primeCert21913601 : Nat.Prime 21913601 := by
  refine lucas_checked 21913601 6 7 [(2, 13), (5, 2), (107, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 107)

set_option maxRecDepth 8192 in
private theorem primeCert4464641 : Nat.Prime 4464641 := by
  refine lucas_checked 4464641 6 6 [(2, 13), (5, 1), (109, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 109)

set_option maxRecDepth 8192 in
private theorem primeCert28745729 : Nat.Prime 28745729 := by
  refine lucas_checked 28745729 6 7 [(2, 13), (11, 2), (29, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 29)

set_option maxRecDepth 8192 in
private theorem primeCert13631489 : Nat.Prime 13631489 := by
  refine lucas_checked 13631489 15 6 [(2, 20), (13, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 13)

set_option maxRecDepth 8192 in
private theorem primeCert84344833 : Nat.Prime 84344833 := by
  refine lucas_checked 84344833 10 7 [(2, 16), (3, 2), (11, 1), (13, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 13)

set_option maxRecDepth 8192 in
private theorem primeCert1417217 : Nat.Prime 1417217 := by
  refine lucas_checked 1417217 3 6 [(2, 13), (173, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 173)

set_option maxRecDepth 8192 in
private theorem primeCert48406529 : Nat.Prime 48406529 := by
  refine lucas_checked 48406529 6 7 [(2, 13), (19, 1), (311, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 311)

set_option maxRecDepth 8192 in
private theorem primeCert16269313 : Nat.Prime 16269313 := by
  refine lucas_checked 16269313 10 6 [(2, 14), (3, 1), (331, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 331)

set_option maxRecDepth 8192 in
private theorem primeCert8134657 : Nat.Prime 8134657 := by
  refine lucas_checked 8134657 7 6 [(2, 13), (3, 1), (331, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 331)

set_option maxRecDepth 8192 in
private theorem primeCert581047 : Nat.Prime 581047 := by
  refine lucas_checked 581047 5 5 [(2, 1), (3, 1), (113, 1), (857, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 113)
  · exact (by norm_num : Nat.Prime 857)

set_option maxRecDepth 8192 in
private theorem primeCert20242433 : Nat.Prime 20242433 := by
  refine lucas_checked 20242433 5 7 [(2, 13), (7, 1), (353, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 353)

set_option maxRecDepth 8192 in
private theorem primeCert18825217 : Nat.Prime 18825217 := by
  refine lucas_checked 18825217 5 7 [(2, 14), (3, 1), (383, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 383)

set_option maxRecDepth 8192 in
private theorem primeCert21577729 : Nat.Prime 21577729 := by
  refine lucas_checked 21577729 7 7 [(2, 14), (3, 1), (439, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 439)

set_option maxRecDepth 8192 in
private theorem primeCert18964481 : Nat.Prime 18964481 := by
  refine lucas_checked 18964481 6 7 [(2, 13), (5, 1), (463, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 463)

set_option maxRecDepth 8192 in
private theorem primeCert3160747 : Nat.Prime 3160747 := by
  refine lucas_checked 3160747 3 6 [(2, 1), (3, 2), (89, 1), (1973, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 89)
  · exact (by norm_num : Nat.Prime 1973)

set_option maxRecDepth 8192 in
private theorem primeCert24526849 : Nat.Prime 24526849 := by
  refine lucas_checked 24526849 11 7 [(2, 14), (3, 1), (499, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 499)

set_option maxRecDepth 8192 in
private theorem primeCert4169729 : Nat.Prime 4169729 := by
  refine lucas_checked 4169729 3 6 [(2, 13), (509, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 509)

set_option maxRecDepth 8192 in
private theorem primeCert155189249 : Nat.Prime 155189249 := by
  refine lucas_checked 155189249 6 7 [(2, 22), (37, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 37)

set_option maxRecDepth 8192 in
private theorem primeCert29147137 : Nat.Prime 29147137 := by
  refine lucas_checked 29147137 10 7 [(2, 14), (3, 1), (593, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 593)

set_option maxRecDepth 8192 in
private theorem primeCert274973 : Nat.Prime 274973 := by
  refine lucas_checked 274973 2 5 [(2, 2), (68743, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 68743)

set_option maxRecDepth 8192 in
private theorem primeCert68902913 : Nat.Prime 68902913 := by
  refine lucas_checked 68902913 5 7 [(2, 13), (13, 1), (647, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 647)

set_option maxRecDepth 8192 in
private theorem primeCert39165953 : Nat.Prime 39165953 := by
  refine lucas_checked 39165953 6 7 [(2, 13), (7, 1), (683, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 683)

set_option maxRecDepth 8192 in
private theorem primeCert343561 : Nat.Prime 343561 := by
  refine lucas_checked 343561 38 5 [(2, 3), (3, 1), (5, 1), (7, 1), (409, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 409)

set_option maxRecDepth 8192 in
private theorem primeCert28303361 : Nat.Prime 28303361 := by
  refine lucas_checked 28303361 6 7 [(2, 13), (5, 1), (691, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 691)

set_option maxRecDepth 8192 in
private theorem primeCert34848769 : Nat.Prime 34848769 := by
  refine lucas_checked 34848769 11 7 [(2, 14), (3, 1), (709, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 709)

set_option maxRecDepth 8192 in
private theorem primeCert6086657 : Nat.Prime 6086657 := by
  refine lucas_checked 6086657 3 6 [(2, 13), (743, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 743)

set_option maxRecDepth 8192 in
private theorem primeCert6234113 : Nat.Prime 6234113 := by
  refine lucas_checked 6234113 3 6 [(2, 13), (761, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 761)

set_option maxRecDepth 8192 in
private theorem primeCert6725633 : Nat.Prime 6725633 := by
  refine lucas_checked 6725633 3 6 [(2, 13), (821, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 821)

set_option maxRecDepth 8192 in
private theorem primeCert1120939 : Nat.Prime 1120939 := by
  refine lucas_checked 1120939 2 6 [(2, 1), (3, 1), (7, 1), (13, 1), (2053, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 2053)

set_option maxRecDepth 8192 in
private theorem primeCert6873089 : Nat.Prime 6873089 := by
  refine lucas_checked 6873089 3 6 [(2, 13), (839, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 839)

set_option maxRecDepth 8192 in
private theorem primeCert7462913 : Nat.Prime 7462913 := by
  refine lucas_checked 7462913 3 6 [(2, 13), (911, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 911)

set_option maxRecDepth 8192 in
private theorem primeCert1243819 : Nat.Prime 1243819 := by
  refine lucas_checked 1243819 2 6 [(2, 1), (3, 2), (43, 1), (1607, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 43)
  · exact (by norm_num : Nat.Prime 1607)

set_option maxRecDepth 8192 in
private theorem primeCert54648833 : Nat.Prime 54648833 := by
  refine lucas_checked 54648833 5 7 [(2, 13), (7, 1), (953, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 953)

set_option maxRecDepth 8192 in
private theorem primeCert138846209 : Nat.Prime 138846209 := by
  refine lucas_checked 138846209 6 7 [(2, 13), (17, 1), (997, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 997)

set_option maxRecDepth 8192 in
private theorem primeCert52543489 : Nat.Prime 52543489 := by
  refine lucas_checked 52543489 7 7 [(2, 14), (3, 1), (1069, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 1069)

set_option maxRecDepth 8192 in
private theorem primeCert5254349 : Nat.Prime 5254349 := by
  refine lucas_checked 5254349 2 6 [(2, 2), (11, 1), (119417, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 119417)

set_option maxRecDepth 8192 in
private theorem primeCert120659969 : Nat.Prime 120659969 := by
  refine lucas_checked 120659969 6 7 [(2, 13), (11, 1), (13, 1), (103, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 103)

set_option maxRecDepth 8192 in
private theorem primeCert9330689 : Nat.Prime 9330689 := by
  refine lucas_checked 9330689 3 6 [(2, 13), (17, 1), (67, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 67)

set_option maxRecDepth 8192 in
private theorem primeCert160571393 : Nat.Prime 160571393 := by
  refine lucas_checked 160571393 5 7 [(2, 13), (17, 1), (1153, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 1153)

set_option maxRecDepth 8192 in
private theorem primeCert49438721 : Nat.Prime 49438721 := by
  refine lucas_checked 49438721 13 7 [(2, 13), (5, 1), (17, 1), (71, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 71)

set_option maxRecDepth 8192 in
private theorem primeCert1810433 : Nat.Prime 1810433 := by
  refine lucas_checked 1810433 5 6 [(2, 13), (13, 1), (17, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 17)

set_option maxRecDepth 8192 in
private theorem primeCert10067969 : Nat.Prime 10067969 := by
  refine lucas_checked 10067969 3 6 [(2, 13), (1229, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 1229)

set_option maxRecDepth 8192 in
private theorem primeCert10559489 : Nat.Prime 10559489 := by
  refine lucas_checked 10559489 3 6 [(2, 13), (1289, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 1289)

set_option maxRecDepth 8192 in
private theorem primeCert11886593 : Nat.Prime 11886593 := by
  refine lucas_checked 11886593 3 6 [(2, 13), (1451, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 1451)

set_option maxRecDepth 8192 in
private theorem primeCert1981099 : Nat.Prime 1981099 := by
  refine lucas_checked 1981099 7 6 [(2, 1), (3, 4), (7, 1), (1747, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 1747)

set_option maxRecDepth 8192 in
private theorem primeCert12230657 : Nat.Prime 12230657 := by
  refine lucas_checked 12230657 3 6 [(2, 13), (1493, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 1493)

set_option maxRecDepth 8192 in
private theorem primeCert147357697 : Nat.Prime 147357697 := by
  refine lucas_checked 147357697 5 7 [(2, 15), (3, 1), (1499, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 1499)

set_option maxRecDepth 8192 in
private theorem primeCert73678849 : Nat.Prime 73678849 := by
  refine lucas_checked 73678849 7 7 [(2, 14), (3, 1), (1499, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 1499)

private theorem balance_above_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 * ∏ p ∈ P, p := by
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hv => hr3
      ((hs r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hv⟩)
    omega
  have h3n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  refine ⟨_, ?_, E⟩
  intro p hp
  obtain ⟨pr, htwo⟩ := hP p hp
  have hthree : p ≠ 3 := by simpa using (Finset.mem_filter.mp hp).2
  exact ⟨pr, by have := pr.two_le; omega⟩

private theorem exclude64 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*64) = 64) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h1716841910146256242328924544641 := start 1716841910146256242328924544641 64 primeCert1716841910146256242328924544641 (by decide) (residue_div 1716841910146256242328924544641 2 3 64 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact square 1716841910146256242328924544641 7 (by norm_num : Nat.Prime 7) (by decide) h1716841910146256242328924544641 (by decide)

private theorem exclude128 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*128) = 128) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h275201 := start 275201 128 primeCert275201 (by decide) (residue_div 275201 2 3 128 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h15289 := step 275201 15289 (by norm_num : Nat.Prime 15289) (by decide) h275201 (by decide)
  have h257 := start 257 128 (by norm_num : Nat.Prime 257) (by decide) (residue_div 257 2 3 128 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h43 := step 257 43 (by norm_num : Nat.Prime 43) (by decide) h257 (by decide)
  exact collide 15289 43 11 (by norm_num : Nat.Prime 11) (by decide) h15289 h43 (by decide) (by decide) (by decide)

private theorem exclude256 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*256) = 256) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h12289 := start 12289 256 (by norm_num : Nat.Prime 12289) (by decide) (residue_div 12289 3 3 256 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1229 := step 12289 1229 (by norm_num : Nat.Prime 1229) (by decide) h12289 (by decide)
  exact collide 12289 1229 5 (by norm_num : Nat.Prime 5) (by decide) h12289 h1229 (by decide) (by decide) (by decide)

private theorem exclude512 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*512) = 512) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h22320686081 := start 22320686081 512 primeCert22320686081 (by decide) (residue_div 22320686081 3 3 512 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h134382593 := start 134382593 512 primeCert134382593 (by decide) (residue_div 134382593 3 3 512 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h100543631 := step 22320686081 100543631 primeCert100543631 (by decide) h22320686081 (by decide)
  have h6959 := step 100543631 6959 (by norm_num : Nat.Prime 6959) (by decide) h100543631 (by decide)
  have h173 := step 134382593 173 (by norm_num : Nat.Prime 173) (by decide) h134382593 (by decide)
  exact collide 6959 173 29 (by norm_num : Nat.Prime 29) (by decide) h6959 h173 (by decide) (by decide) (by decide)

private theorem exclude1024 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*1024) = 1024) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h59393 := start 59393 1024 (by norm_num : Nat.Prime 59393) (by decide) (residue_div 59393 3 3 1024 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h521 := step 59393 521 (by norm_num : Nat.Prime 521) (by decide) h59393 (by decide)
  have h29 := step 521 29 (by norm_num : Nat.Prime 29) (by decide) h521 (by decide)
  have h19 := step 59393 19 (by norm_num : Nat.Prime 19) (by decide) h59393 (by decide)
  exact collide 29 19 5 (by norm_num : Nat.Prime 5) (by decide) h29 h19 (by decide) (by decide) (by decide)

private theorem exclude2048 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*2048) = 2048) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h790529 := start 790529 2048 primeCert790529 (by decide) (residue_div 790529 3 3 2048 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h2027 := step 790529 2027 (by norm_num : Nat.Prime 2027) (by decide) h790529 (by decide)
  exact square 2027 13 (by norm_num : Nat.Prime 13) (by decide) h2027 (by decide)

private theorem exclude8192 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*8192) = 8192) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h8468256208273409 := start 8468256208273409 8192 primeCert8468256208273409 (by decide) (residue_div 8468256208273409 4 3 8192 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h141481 := step 8468256208273409 141481 (by norm_num : Nat.Prime 141481) (by decide) h8468256208273409 (by decide)
  have h109 := step 141481 109 (by norm_num : Nat.Prime 109) (by decide) h141481 (by decide)
  exact collide 8468256208273409 109 5 (by norm_num : Nat.Prime 5) (by decide) h8468256208273409 h109 (by decide) (by decide) (by decide)

private theorem exclude12288 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*12288) = 12288) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h32686081 := start 32686081 12288 primeCert32686081 (by decide) (residue_div 32686081 4 3 12288 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h4969 := step 32686081 4969 (by norm_num : Nat.Prime 4969) (by decide) h32686081 (by decide)
  have h13 := step 32686081 13 (by norm_num : Nat.Prime 13) (by decide) h32686081 (by decide)
  exact collide 4969 13 7 (by norm_num : Nat.Prime 7) (by decide) h4969 h13 (by decide) (by decide) (by decide)

private theorem exclude16384 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*16384) = 16384) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h7814629721992554719390301061121 := start 7814629721992554719390301061121 16384 primeCert7814629721992554719390301061121 (by decide) (residue_div 7814629721992554719390301061121 4 3 16384 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h395610960829107138569 := step 7814629721992554719390301061121 395610960829107138569 primeCert395610960829107138569 (by decide) h7814629721992554719390301061121 (by decide)
  have h4049471 := step 7814629721992554719390301061121 4049471 primeCert4049471 (by decide) h7814629721992554719390301061121 (by decide)
  exact collide 395610960829107138569 4049471 7 (by norm_num : Nat.Prime 7) (by decide) h395610960829107138569 h4049471 (by decide) (by decide) (by decide)

private theorem exclude20480 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*20480) = 20480) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h40961 := start 40961 20480 (by norm_num : Nat.Prime 40961) (by decide) (residue_div 40961 4 3 20480 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h6827 := step 40961 6827 (by norm_num : Nat.Prime 6827) (by decide) h40961 (by decide)
  have h569 := step 6827 569 (by norm_num : Nat.Prime 569) (by decide) h6827 (by decide)
  have h19 := step 569 19 (by norm_num : Nat.Prime 19) (by decide) h569 (by decide)
  exact collide 569 19 5 (by norm_num : Nat.Prime 5) (by decide) h569 h19 (by decide) (by decide) (by decide)

private theorem exclude28672 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*28672) = 28672) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h1376257 := start 1376257 28672 primeCert1376257 (by decide) (residue_div 1376257 4 3 28672 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1231 := step 1376257 1231 (by norm_num : Nat.Prime 1231) (by decide) h1376257 (by decide)
  have h43 := step 1376257 43 (by norm_num : Nat.Prime 43) (by decide) h1376257 (by decide)
  exact collide 1231 43 11 (by norm_num : Nat.Prime 11) (by decide) h1231 h43 (by decide) (by decide) (by decide)

private theorem exclude32768 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*32768) = 32768) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h786433 := start 786433 32768 primeCert786433 (by decide) (residue_div 786433 4 3 32768 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h65537 := start 65537 32768 (by norm_num : Nat.Prime 65537) (by decide) (residue_div 65537 4 3 32768 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact collide 786433 65537 11 (by norm_num : Nat.Prime 11) (by decide) h786433 h65537 (by decide) (by decide) (by decide)

private theorem exclude77824 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*77824) = 77824) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h57901057 := start 57901057 77824 primeCert57901057 (by decide) (residue_div 57901057 5 3 77824 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h659 := step 57901057 659 (by norm_num : Nat.Prime 659) (by decide) h57901057 (by decide)
  have h197 := step 57901057 197 (by norm_num : Nat.Prime 197) (by decide) h57901057 (by decide)
  exact collide 659 197 11 (by norm_num : Nat.Prime 11) (by decide) h659 h197 (by decide) (by decide) (by decide)

private theorem exclude94208 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*94208) = 94208) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h188417 := start 188417 94208 primeCert188417 (by decide) (residue_div 188417 5 3 94208 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1013 := step 188417 1013 (by norm_num : Nat.Prime 1013) (by decide) h188417 (by decide)
  exact square 1013 13 (by norm_num : Nat.Prime 13) (by decide) h1013 (by decide)

private theorem exclude126976 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*126976) = 126976) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h45457409 := start 45457409 126976 primeCert45457409 (by decide) (residue_div 45457409 5 3 126976 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h569 := step 45457409 569 (by norm_num : Nat.Prime 569) (by decide) h45457409 (by decide)
  exact collide 45457409 569 5 (by norm_num : Nat.Prime 5) (by decide) h45457409 h569 (by decide) (by decide) (by decide)

private theorem exclude151552 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*151552) = 151552) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h150945793 := start 150945793 151552 primeCert150945793 (by decide) (residue_div 150945793 5 3 151552 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h75472897 := step 150945793 75472897 primeCert75472897 (by decide) h150945793 (by decide)
  exact square 75472897 6143 (by norm_num : Nat.Prime 6143) (by decide) h75472897 (by decide)

private theorem exclude176128 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*176128) = 176128) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h31703041 := start 31703041 176128 primeCert31703041 (by decide) (residue_div 31703041 5 3 176128 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h37123 := step 31703041 37123 (by norm_num : Nat.Prime 37123) (by decide) h31703041 (by decide)
  have h9281 := step 37123 9281 (by norm_num : Nat.Prime 9281) (by decide) h37123 (by decide)
  exact collide 31703041 9281 7 (by norm_num : Nat.Prime 7) (by decide) h31703041 h9281 (by decide) (by decide) (by decide)

private theorem exclude192512 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*192512) = 192512) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h87785473 := start 87785473 192512 primeCert87785473 (by decide) (residue_div 87785473 5 3 192512 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h6270391 := step 87785473 6270391 primeCert6270391 (by decide) h87785473 (by decide)
  have h783799 := step 6270391 783799 primeCert783799 (by decide) h6270391 (by decide)
  exact square 783799 5 (by norm_num : Nat.Prime 5) (by decide) h783799 (by decide)

private theorem exclude438272 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*438272) = 438272) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h21913601 := start 21913601 438272 primeCert21913601 (by decide) (residue_div 21913601 5 3 438272 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h13477 := step 21913601 13477 (by norm_num : Nat.Prime 13477) (by decide) h21913601 (by decide)
  have h293 := step 13477 293 (by norm_num : Nat.Prime 293) (by decide) h13477 (by decide)
  exact square 293 7 (by norm_num : Nat.Prime 7) (by decide) h293 (by decide)

private theorem exclude446464 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*446464) = 446464) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h4464641 := start 4464641 446464 primeCert4464641 (by decide) (residue_div 4464641 5 3 446464 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact square 4464641 13 (by norm_num : Nat.Prime 13) (by decide) h4464641 (by decide)

private theorem exclude495616 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*495616) = 495616) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h28745729 := start 28745729 495616 primeCert28745729 (by decide) (residue_div 28745729 5 3 495616 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h311 := step 28745729 311 (by norm_num : Nat.Prime 311) (by decide) h28745729 (by decide)
  exact collide 28745729 311 13 (by norm_num : Nat.Prime 13) (by decide) h28745729 h311 (by decide) (by decide) (by decide)

private theorem exclude524288 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*524288) = 524288) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h13631489 := start 13631489 524288 primeCert13631489 (by decide) (residue_div 13631489 5 3 524288 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h16829 := step 13631489 16829 (by norm_num : Nat.Prime 16829) (by decide) h13631489 (by decide)
  exact collide 13631489 16829 5 (by norm_num : Nat.Prime 5) (by decide) h13631489 h16829 (by decide) (by decide) (by decide)

private theorem exclude585728 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*585728) = 585728) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h84344833 := start 84344833 585728 primeCert84344833 (by decide) (residue_div 84344833 5 3 585728 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h13183 := step 84344833 13183 (by norm_num : Nat.Prime 13183) (by decide) h84344833 (by decide)
  have h103 := step 13183 103 (by norm_num : Nat.Prime 103) (by decide) h13183 (by decide)
  have h13 := step 103 13 (by norm_num : Nat.Prime 13) (by decide) h103 (by decide)
  exact collide 84344833 13 7 (by norm_num : Nat.Prime 7) (by decide) h84344833 h13 (by decide) (by decide) (by decide)

private theorem exclude708608 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*708608) = 708608) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h1417217 := start 1417217 708608 primeCert1417217 (by decide) (residue_div 1417217 5 3 708608 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h197 := step 1417217 197 (by norm_num : Nat.Prime 197) (by decide) h1417217 (by decide)
  exact collide 1417217 197 11 (by norm_num : Nat.Prime 11) (by decide) h1417217 h197 (by decide) (by decide) (by decide)

private theorem exclude1273856 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*1273856) = 1273856) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h48406529 := start 48406529 1273856 primeCert48406529 (by decide) (residue_div 48406529 6 3 1273856 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h293 := step 48406529 293 (by norm_num : Nat.Prime 293) (by decide) h48406529 (by decide)
  exact square 293 7 (by norm_num : Nat.Prime 7) (by decide) h293 (by decide)

private theorem exclude1355776 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*1355776) = 1355776) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h16269313 := start 16269313 1355776 primeCert16269313 (by decide) (residue_div 16269313 6 3 1355776 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h8134657 := step 16269313 8134657 primeCert8134657 (by decide) h16269313 (by decide)
  have h581047 := step 8134657 581047 primeCert581047 (by decide) h8134657 (by decide)
  have h13 := step 581047 13 (by norm_num : Nat.Prime 13) (by decide) h581047 (by decide)
  exact collide 8134657 13 7 (by norm_num : Nat.Prime 7) (by decide) h8134657 h13 (by decide) (by decide) (by decide)

private theorem exclude1445888 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*1445888) = 1445888) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h20242433 := start 20242433 1445888 primeCert20242433 (by decide) (residue_div 20242433 6 3 1445888 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h6761 := step 20242433 6761 (by norm_num : Nat.Prime 6761) (by decide) h20242433 (by decide)
  exact square 6761 7 (by norm_num : Nat.Prime 7) (by decide) h6761 (by decide)

private theorem exclude1568768 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*1568768) = 1568768) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h18825217 := start 18825217 1568768 primeCert18825217 (by decide) (residue_div 18825217 6 3 1568768 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h21839 := step 18825217 21839 (by norm_num : Nat.Prime 21839) (by decide) h18825217 (by decide)
  have h13 := step 21839 13 (by norm_num : Nat.Prime 13) (by decide) h21839 (by decide)
  exact collide 21839 13 7 (by norm_num : Nat.Prime 7) (by decide) h21839 h13 (by decide) (by decide) (by decide)

private theorem exclude1798144 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*1798144) = 1798144) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h21577729 := start 21577729 1798144 primeCert21577729 (by decide) (residue_div 21577729 6 3 1798144 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h113567 := step 21577729 113567 (by norm_num : Nat.Prime 113567) (by decide) h21577729 (by decide)
  exact square 113567 13 (by norm_num : Nat.Prime 13) (by decide) h113567 (by decide)

private theorem exclude1896448 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*1896448) = 1896448) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h18964481 := start 18964481 1896448 primeCert18964481 (by decide) (residue_div 18964481 6 3 1896448 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h3160747 := step 18964481 3160747 primeCert3160747 (by decide) h18964481 (by decide)
  exact square 3160747 59 (by norm_num : Nat.Prime 59) (by decide) h3160747 (by decide)

private theorem exclude2043904 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*2043904) = 2043904) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h24526849 := start 24526849 2043904 primeCert24526849 (by decide) (residue_div 24526849 6 3 2043904 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact square 24526849 5 (by norm_num : Nat.Prime 5) (by decide) h24526849 (by decide)

private theorem exclude2084864 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*2084864) = 2084864) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h4169729 := start 4169729 2084864 primeCert4169729 (by decide) (residue_div 4169729 6 3 2084864 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1061 := step 4169729 1061 (by norm_num : Nat.Prime 1061) (by decide) h4169729 (by decide)
  have h59 := step 1061 59 (by norm_num : Nat.Prime 59) (by decide) h1061 (by decide)
  exact collide 4169729 59 5 (by norm_num : Nat.Prime 5) (by decide) h4169729 h59 (by decide) (by decide) (by decide)

private theorem exclude2097152 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*2097152) = 2097152) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h155189249 := start 155189249 2097152 primeCert155189249 (by decide) (residue_div 155189249 6 3 2097152 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact square 155189249 5 (by norm_num : Nat.Prime 5) (by decide) h155189249 (by decide)

private theorem exclude2428928 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*2428928) = 2428928) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h29147137 := start 29147137 2428928 primeCert29147137 (by decide) (residue_div 29147137 6 3 2428928 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h274973 := step 29147137 274973 primeCert274973 (by decide) h29147137 (by decide)
  have h6547 := step 274973 6547 (by norm_num : Nat.Prime 6547) (by decide) h274973 (by decide)
  have h1637 := step 6547 1637 (by norm_num : Nat.Prime 1637) (by decide) h6547 (by decide)
  exact collide 274973 1637 7 (by norm_num : Nat.Prime 7) (by decide) h274973 h1637 (by decide) (by decide) (by decide)

private theorem exclude2650112 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*2650112) = 2650112) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h68902913 := start 68902913 2650112 primeCert68902913 (by decide) (residue_div 68902913 6 3 2650112 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact square 68902913 59 (by norm_num : Nat.Prime 59) (by decide) h68902913 (by decide)

private theorem exclude2797568 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*2797568) = 2797568) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h39165953 := start 39165953 2797568 primeCert39165953 (by decide) (residue_div 39165953 6 3 2797568 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h343561 := step 39165953 343561 primeCert343561 (by decide) h39165953 (by decide)
  have h607 := step 343561 607 (by norm_num : Nat.Prime 607) (by decide) h343561 (by decide)
  exact collide 39165953 607 19 (by norm_num : Nat.Prime 19) (by decide) h39165953 h607 (by decide) (by decide) (by decide)

private theorem exclude2830336 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*2830336) = 2830336) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h28303361 := start 28303361 2830336 primeCert28303361 (by decide) (residue_div 28303361 6 3 2830336 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h919 := step 28303361 919 (by norm_num : Nat.Prime 919) (by decide) h28303361 (by decide)
  have h59 := step 28303361 59 (by norm_num : Nat.Prime 59) (by decide) h28303361 (by decide)
  exact collide 919 59 5 (by norm_num : Nat.Prime 5) (by decide) h919 h59 (by decide) (by decide) (by decide)

private theorem exclude2904064 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*2904064) = 2904064) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h34848769 := start 34848769 2904064 primeCert34848769 (by decide) (residue_div 34848769 6 3 2904064 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h7727 := step 34848769 7727 (by norm_num : Nat.Prime 7727) (by decide) h34848769 (by decide)
  have h41 := step 34848769 41 (by norm_num : Nat.Prime 41) (by decide) h34848769 (by decide)
  exact collide 7727 41 7 (by norm_num : Nat.Prime 7) (by decide) h7727 h41 (by decide) (by decide) (by decide)

private theorem exclude3043328 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*3043328) = 3043328) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h6086657 := start 6086657 3043328 primeCert6086657 (by decide) (residue_div 6086657 6 3 3043328 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1289 := step 6086657 1289 (by norm_num : Nat.Prime 1289) (by decide) h6086657 (by decide)
  have h787 := step 6086657 787 (by norm_num : Nat.Prime 787) (by decide) h6086657 (by decide)
  have h197 := step 787 197 (by norm_num : Nat.Prime 197) (by decide) h787 (by decide)
  have h43 := step 1289 43 (by norm_num : Nat.Prime 43) (by decide) h1289 (by decide)
  exact collide 197 43 11 (by norm_num : Nat.Prime 11) (by decide) h197 h43 (by decide) (by decide) (by decide)

private theorem exclude3117056 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*3117056) = 3117056) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h6234113 := start 6234113 3117056 primeCert6234113 (by decide) (residue_div 6234113 6 3 3117056 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h2671 := step 6234113 2671 (by norm_num : Nat.Prime 2671) (by decide) h6234113 (by decide)
  have h389 := step 6234113 389 (by norm_num : Nat.Prime 389) (by decide) h6234113 (by decide)
  have h167 := step 2671 167 (by norm_num : Nat.Prime 167) (by decide) h2671 (by decide)
  have h13 := step 389 13 (by norm_num : Nat.Prime 13) (by decide) h389 (by decide)
  exact collide 167 13 7 (by norm_num : Nat.Prime 7) (by decide) h167 h13 (by decide) (by decide) (by decide)

private theorem exclude3362816 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*3362816) = 3362816) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h6725633 := start 6725633 3362816 primeCert6725633 (by decide) (residue_div 6725633 6 3 3362816 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1120939 := step 6725633 1120939 primeCert1120939 (by decide) h6725633 (by decide)
  have h1367 := step 1120939 1367 (by norm_num : Nat.Prime 1367) (by decide) h1120939 (by decide)
  have h19 := step 1367 19 (by norm_num : Nat.Prime 19) (by decide) h1367 (by decide)
  exact collide 1120939 19 5 (by norm_num : Nat.Prime 5) (by decide) h1120939 h19 (by decide) (by decide) (by decide)

private theorem exclude3436544 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*3436544) = 3436544) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h6873089 := start 6873089 3436544 primeCert6873089 (by decide) (residue_div 6873089 6 3 3436544 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1423 := step 6873089 1423 (by norm_num : Nat.Prime 1423) (by decide) h6873089 (by decide)
  have h89 := step 1423 89 (by norm_num : Nat.Prime 89) (by decide) h1423 (by decide)
  exact collide 6873089 89 5 (by norm_num : Nat.Prime 5) (by decide) h6873089 h89 (by decide) (by decide) (by decide)

private theorem exclude3731456 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*3731456) = 3731456) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h7462913 := start 7462913 3731456 primeCert7462913 (by decide) (residue_div 7462913 6 3 3731456 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1243819 := step 7462913 1243819 primeCert1243819 (by decide) h7462913 (by decide)
  have h62191 := step 1243819 62191 (by norm_num : Nat.Prime 62191) (by decide) h1243819 (by decide)
  exact square 62191 13 (by norm_num : Nat.Prime 13) (by decide) h62191 (by decide)

private theorem exclude3903488 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*3903488) = 3903488) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h54648833 := start 54648833 3903488 primeCert54648833 (by decide) (residue_div 54648833 6 3 3903488 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h80603 := step 54648833 80603 (by norm_num : Nat.Prime 80603) (by decide) h54648833 (by decide)
  have h2239 := step 80603 2239 (by norm_num : Nat.Prime 2239) (by decide) h80603 (by decide)
  have h113 := step 54648833 113 (by norm_num : Nat.Prime 113) (by decide) h54648833 (by decide)
  have h19 := step 113 19 (by norm_num : Nat.Prime 19) (by decide) h113 (by decide)
  exact collide 2239 19 5 (by norm_num : Nat.Prime 5) (by decide) h2239 h19 (by decide) (by decide) (by decide)

private theorem exclude4083712 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*4083712) = 4083712) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h138846209 := start 138846209 4083712 primeCert138846209 (by decide) (residue_div 138846209 6 3 4083712 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h149297 := step 138846209 149297 (by norm_num : Nat.Prime 149297) (by decide) h138846209 (by decide)
  have h149 := step 149297 149 (by norm_num : Nat.Prime 149) (by decide) h149297 (by decide)
  exact square 149 5 (by norm_num : Nat.Prime 5) (by decide) h149 (by decide)

private theorem exclude4378624 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*4378624) = 4378624) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h52543489 := start 52543489 4378624 primeCert52543489 (by decide) (residue_div 52543489 6 3 4378624 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h5254349 := step 52543489 5254349 primeCert5254349 (by decide) h52543489 (by decide)
  exact square 5254349 5 (by norm_num : Nat.Prime 5) (by decide) h5254349 (by decide)

private theorem exclude4640768 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*4640768) = 4640768) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h120659969 := start 120659969 4640768 primeCert120659969 (by decide) (residue_div 120659969 6 3 4640768 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h89 := step 120659969 89 (by norm_num : Nat.Prime 89) (by decide) h120659969 (by decide)
  exact collide 120659969 89 5 (by norm_num : Nat.Prime 5) (by decide) h120659969 h89 (by decide) (by decide) (by decide)

private theorem exclude4665344 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*4665344) = 4665344) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h9330689 := start 9330689 4665344 primeCert9330689 (by decide) (residue_div 9330689 6 3 4665344 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h79 := step 9330689 79 (by norm_num : Nat.Prime 79) (by decide) h9330689 (by decide)
  exact collide 9330689 79 5 (by norm_num : Nat.Prime 5) (by decide) h9330689 h79 (by decide) (by decide) (by decide)

private theorem exclude4722688 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*4722688) = 4722688) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h160571393 := start 160571393 4722688 primeCert160571393 (by decide) (residue_div 160571393 6 3 4722688 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h719 := step 160571393 719 (by norm_num : Nat.Prime 719) (by decide) h160571393 (by decide)
  have h19 := step 160571393 19 (by norm_num : Nat.Prime 19) (by decide) h160571393 (by decide)
  exact collide 719 19 5 (by norm_num : Nat.Prime 5) (by decide) h719 h19 (by decide) (by decide) (by decide)

private theorem exclude4943872 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*4943872) = 4943872) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h49438721 := start 49438721 4943872 primeCert49438721 (by decide) (residue_div 49438721 6 3 4943872 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1810433 := start 1810433 4943872 primeCert1810433 (by decide) (residue_div 1810433 6 3 4943872 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact collide 49438721 1810433 19 (by norm_num : Nat.Prime 19) (by decide) h49438721 h1810433 (by decide) (by decide) (by decide)

private theorem exclude5033984 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*5033984) = 5033984) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h10067969 := start 10067969 5033984 primeCert10067969 (by decide) (residue_div 10067969 6 3 5033984 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h30509 := step 10067969 30509 (by norm_num : Nat.Prime 30509) (by decide) h10067969 (by decide)
  exact collide 10067969 30509 5 (by norm_num : Nat.Prime 5) (by decide) h10067969 h30509 (by decide) (by decide) (by decide)

private theorem exclude5279744 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*5279744) = 5279744) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h10559489 := start 10559489 5279744 primeCert10559489 (by decide) (residue_div 10559489 6 3 5279744 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h7489 := step 10559489 7489 (by norm_num : Nat.Prime 7489) (by decide) h10559489 (by decide)
  exact collide 10559489 7489 5 (by norm_num : Nat.Prime 5) (by decide) h10559489 h7489 (by decide) (by decide) (by decide)

private theorem exclude5943296 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*5943296) = 5943296) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h11886593 := start 11886593 5943296 primeCert11886593 (by decide) (residue_div 11886593 6 3 5943296 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h1981099 := step 11886593 1981099 primeCert1981099 (by decide) h11886593 (by decide)
  exact square 1981099 5 (by norm_num : Nat.Prime 5) (by decide) h1981099 (by decide)

private theorem exclude6115328 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*6115328) = 6115328) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h12230657 := start 12230657 6115328 primeCert12230657 (by decide) (residue_div 12230657 6 3 6115328 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h277 := step 12230657 277 (by norm_num : Nat.Prime 277) (by decide) h12230657 (by decide)
  have h223 := step 12230657 223 (by norm_num : Nat.Prime 223) (by decide) h12230657 (by decide)
  have h139 := step 277 139 (by norm_num : Nat.Prime 139) (by decide) h277 (by decide)
  exact collide 223 139 7 (by norm_num : Nat.Prime 7) (by decide) h223 h139 (by decide) (by decide) (by decide)

private theorem exclude6139904 {e : ℕ} {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1)) (hm : e % (2*6139904) = 6139904) : False := by
  obtain ⟨start,step,collide,square⟩ := C
  have h147357697 := start 147357697 6139904 primeCert147357697 (by decide) (residue_div 147357697 6 3 6139904 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h73678849 := step 147357697 73678849 primeCert73678849 (by decide) h147357697 (by decide)
  exact square 73678849 5 (by norm_num : Nat.Prime 5) (by decide) h73678849 (by decide)


private theorem low_cofactor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    {P : Finset ℕ} (C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → (n.factorization 3)%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1))
    (hm : n.factorization 3 % 8192=4096) :
    Squarefree (((1+3^4096)/2):ℕ) ∧ ¬ Nat.Prime (((1+3^4096)/2):ℕ) := by
  let G : ℕ := (1+3^4096)/2
  change Squarefree G ∧ ¬G.Prime
  have part : G ∣ 1+3^4096 := by dsimp only [G]; decide +kernel
  have g2 : ¬2∣G := by dsimp only [G]; decide +kernel
  have g3 : ¬3∣G := by dsimp only [G]; decide +kernel
  have dm : 1+3^4096 ∣ 1+3^n.factorization 3 := one_add_pow_dvd_of_odd_mul hm
  have pd := (dvd_pow_self 3 (by decide : (2:ℕ) ≠ 0)).trans (((hs 3).mpr rfl).2.2)
  have pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,pd,hn.2.ne'⟩
  have div : 1+3^n.factorization 3 ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) pf
  constructor
  · refine Nat.squarefree_iff_prime_squarefree.mpr ?_
    intro p hp hp2
    have pg := (dvd_mul_right p p).trans hp2
    have ne2 : p ≠ 2 := fun eq => g2 (eq ▸ pg)
    have ne3 : p ≠ 3 := fun eq => g3 (eq ▸ pg)
    have cp := (Nat.coprime_primes hp Nat.prime_two).mpr ne2
    have sq : p^2 ∣ 2*n := by simpa only [pow_two] using hp2.trans (part.trans (dm.trans div))
    exact ne3 ((hs p).mp ⟨hp,ne2,(cp.pow_left 2).dvd_of_dvd_mul_left sq⟩)
  · intro prime
    have mem := C.1 G 4096 prime (by dsimp only [G]; decide +kernel) part hm
    exact C.2.2.2 G 7 (by decide) (by decide) mem (by dsimp only [G]; decide +kernel)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    64 ≤ n.factorization 3 → 64 ∣ n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ¬ 5 ∣ 1 + 3 ^ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) →
    n.factorization 3 % 8192 = 4096 →
    (∀ s ∈ ([3, 5, 7, 19, 23, 31, 37, 43, 47, 107, 109, 121, 143, 173, 311, 331, 353, 383, 439, 463, 499, 509, 593, 647, 683, 691, 709, 743, 761, 821, 839, 911, 953, 997, 1069, 1133, 1139, 1153, 1207, 1229, 1289, 1451, 1493, 1499] : List ℕ), n.factorization 3 % (2*(4096*s)) ≠ 4096*s) →
    (Squarefree (((1+3^4096)/2):ℕ) ∧ ¬ Nat.Prime (((1+3^4096)/2):ℕ)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    64 ≤ n.factorization 3 → 64 ∣ n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ¬ 5 ∣ 1 + 3 ^ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) →
    65536 ∣ n.factorization 3 →
    n.factorization 3 % 1048576 ≠ 524288 → n.factorization 3 % 4194304 ≠ 2097152 →
    padicValNat 2 n ≤ A

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1.H2 := by
  classical
  rintro ⟨A,pa⟩ ⟨B,pb⟩
  refine ⟨max A B,?_⟩
  intro n hn hs large div64 old v2 budget five mod8
  let e := n.factorization 3
  obtain ⟨P,pbig,E⟩ := balance_above_three hn hs
  have hP (p) (hp : p ∈ P) : p.Prime ∧ p≠2 := ⟨(pbig p hp).1,by have := (pbig p hp).2; omega⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨ch,_,uniq,_,_,sq,root,_⟩ := facts hP hK E
  have C : (∀ p d : ℕ, p.Prime → 3 < p → p ∣ 1+3^d → e%(2*d)=d → p ∈ P) ∧
      (∀ p r : ℕ, r.Prime → 3<r → p∈P → r∣p+1 → r∈P) ∧
      (∀ x y r : ℕ, r.Prime → 3<r → x∈P → y∈P → r∣x+1 → r∣y+1 → x≠y → False) ∧
      (∀ x r : ℕ, r.Prime → 3<r → x∈P → ¬r*r∣x+1) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro p d prime big pd eq
      exact root p prime (by omega) (by simpa using (by omega : p≠3)) (pd.trans (one_add_pow_dvd_of_odd_mul eq))
    · intro x p prime big xin dv
      exact ch p prime (by omega) (by simpa using (by omega : p≠3)) x xin dv
    · intro x y p prime big xin yin dx dy ne
      exact ne (uniq p prime (by omega) (by simpa using (by omega : p≠3)) x xin y yin dx dy)
    · intro x p prime big xin
      exact sq p prime (by omega) (by simpa using (by omega : p≠3)) x xin
  have dv128 : 128 ∣ e := next_divisor (by decide) div64 (exclude64 C)
  have dv256 : 256 ∣ e := next_divisor (by decide) dv128 (exclude128 C)
  have dv512 : 512 ∣ e := next_divisor (by decide) dv256 (exclude256 C)
  have dv1024 : 1024 ∣ e := next_divisor (by decide) dv512 (exclude512 C)
  have dv2048 : 2048 ∣ e := next_divisor (by decide) dv1024 (exclude1024 C)
  have dv4096 : 4096 ∣ e := next_divisor (by decide) dv2048 (exclude2048 C)
  by_cases low : e%8192=4096
  · have skips : ∀ s ∈ ([3, 5, 7, 19, 23, 31, 37, 43, 47, 107, 109, 121, 143, 173, 311, 331, 353, 383, 439, 463, 499, 509, 593, 647, 683, 691, 709, 743, 761, 821, 839, 911, 953, 997, 1069, 1133, 1139, 1153, 1207, 1229, 1289, 1451, 1493, 1499] : List ℕ), n.factorization 3 % (2*(4096*s)) ≠ 4096*s := by
      intro s sm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at sm
      rcases sm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact exclude12288 C
      · exact exclude20480 C
      · exact exclude28672 C
      · exact exclude77824 C
      · exact exclude94208 C
      · exact exclude126976 C
      · exact exclude151552 C
      · exact exclude176128 C
      · exact exclude192512 C
      · exact exclude438272 C
      · exact exclude446464 C
      · exact exclude495616 C
      · exact exclude585728 C
      · exact exclude708608 C
      · exact exclude1273856 C
      · exact exclude1355776 C
      · exact exclude1445888 C
      · exact exclude1568768 C
      · exact exclude1798144 C
      · exact exclude1896448 C
      · exact exclude2043904 C
      · exact exclude2084864 C
      · exact exclude2428928 C
      · exact exclude2650112 C
      · exact exclude2797568 C
      · exact exclude2830336 C
      · exact exclude2904064 C
      · exact exclude3043328 C
      · exact exclude3117056 C
      · exact exclude3362816 C
      · exact exclude3436544 C
      · exact exclude3731456 C
      · exact exclude3903488 C
      · exact exclude4083712 C
      · exact exclude4378624 C
      · exact exclude4640768 C
      · exact exclude4665344 C
      · exact exclude4722688 C
      · exact exclude4943872 C
      · exact exclude5033984 C
      · exact exclude5279744 C
      · exact exclude5943296 C
      · exact exclude6115328 C
      · exact exclude6139904 C
    exact (pa n hn hs large div64 old v2 budget five mod8 low skips (low_cofactor hn hs C low)).trans (le_max_left A B)
  · have dv8192 : 8192 ∣ e := next_divisor (by decide) dv4096 low
    have dv16384 : 16384 ∣ e := next_divisor (by decide) dv8192 (exclude8192 C)
    have dv32768 : 32768 ∣ e := next_divisor (by decide) dv16384 (exclude16384 C)
    have dv65536 : 65536 ∣ e := next_divisor (by decide) dv32768 (exclude32768 C)
    exact (pb n hn hs large div64 old v2 budget five mod8 dv65536 (exclude524288 C)
      (exclude2097152 C)).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1_H2_R1
