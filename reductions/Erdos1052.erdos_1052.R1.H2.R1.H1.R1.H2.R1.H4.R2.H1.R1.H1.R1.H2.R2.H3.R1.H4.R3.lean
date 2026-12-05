import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Ring

-- Credit: @przygodaas-cyber. Uses the parent reduction by @RGerhardt-Pressmind.
-- Divisors of binary cyclotomic values come in part from the Cunningham tables.
-- All primality and divisibility claims below are verified in Lean.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1_H4_R3

namespace BinaryBridge

theorem seed_dvd {a q : ℕ} (phase : a % 16 = 8) (dq : q ∣ a / 8) :
    2^(8*q)+1 ∣ 2^a+1 := by
  have h : Odd (a/8) := ⟨a/16, by omega⟩
  obtain ⟨k, hk⟩ := dq
  have oddK : Odd k := (Nat.odd_mul.mp (hk ▸ h : Odd (q*k))).2
  have split : a = (8*q)*k := by
    rw [Nat.mul_assoc, ←hk]
    omega
  rw [split, pow_mul 2 (8*q) k]
  simpa only [one_pow] using (oddK.nat_add_dvd_pow_add_pow (x := 2^(8*q)) (y := 1))

private theorem supported {U : Finset ℕ} {p a d j z : ℕ} (hp : p.Prime)
    (out : p ∉ ({2,31,223,257,607} : Finset ℕ)) (hblock : z ∣ 4196191)
    (pr : ∀ r ∈ U, Nat.Prime r) (h : p ∣ 2^(a-d)*257^j*z*(∏r∈U,r)) : p ∈ U := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at out
  rcases hp.dvd_mul.mp h with left | right
  · rcases hp.dvd_mul.mp left with pw | hz
    · rcases hp.dvd_mul.mp pw with h2 | h257
      · exact False.elim (out (Or.inl (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two h2)))
      · exact False.elim (out (Or.inr (Or.inr (Or.inr (Or.inl
          (Nat.prime_eq_prime_of_dvd_pow hp (by norm_num : Nat.Prime 257) h257))))))
    · have hd : p ∣ 31*223*607 := hz.trans hblock
      rcases hp.dvd_mul.mp hd with hm | h607
      · rcases hp.dvd_mul.mp hm with h31 | h223
        · exact False.elim (out (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h31))))
        · exact False.elim (out (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h223)))))
      · exact False.elim (out (Or.inr (Or.inr (Or.inr (Or.inr
          ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h607))))))
  · obtain ⟨r,hr,div⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp right
    simpa only [(Nat.prime_dvd_prime_iff_eq hp (pr r hr)).mp div] using hr

theorem available {a q d j : ℕ} {w : ℕ × ℕ} {U V : Finset ℕ}
    (phase : a%16=8) (dq : q ∣ a/8)
    (no991 : 991 ∉ U ∪ V)
    (pr : ∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1)
    (hw : w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)))
    (balance : (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r)) :
    (∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607} : Finset ℕ) → p ∣ 2^(8*q)+1 → p ∈ U) ∧
    (∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607} : Finset ℕ) → t ∣ p+1 → t ∈ U) ∧
    (∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) := by
  have table : ∀ v ∈ ({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)), v.2 ∣ 4196191 := by
    decide +kernel
  have hpU (r : ℕ) (hr : r ∈ U) := pr r (Finset.mem_union_left _ hr)
  have force {t : ℕ} (ht : t.Prime) (out : t ∉ ({2,31,223,257,607} : Finset ℕ))
      (h : t ∣ (2^a+1)*2^w.1*(∏r∈U,(r+1))) : t ∈ U :=
    supported ht out (table w hw) (fun r hr => (hpU r hr).2.1) (balance ▸ h)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hout hd
    exact force hp hout
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hd.trans (seed_dvd phase dq)) _) _)
  · intro p hmem t ht hout hd
    exact force ht hout
      (dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hmem)) _)
  · intro p hmem
    have hu := hpU p hmem
    exact ⟨hu.1, fun h => no991 (h ▸ Finset.mem_union_left V hmem), hu.2.2⟩

end BinaryBridge

namespace BinaryNumerics

private theorem cast_powRem (p b : ℕ) (F : ℕ → ℕ → ℕ)
    (base : ∀ n, F 0 n = 1)
    (suc : ∀ k n, F (k+1) n = (F k (n/2) * F k (n/2) * (if n%2=0 then 1 else b))%p)
    (k n : ℕ) (h : n < 2^k) :
    ((F k n : ℕ) : ZMod p) = (b : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, base]
  | succ k ih =>
    have hk : n/2 < 2^k := by rw [pow_succ] at h; omega
    have ih' := ih (n/2) hk
    rw [suc]
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih']
    split_ifs with parity
    · rw [Nat.cast_one,mul_one,← pow_add]
      congr 1
      omega
    · rw [← pow_add, ← pow_succ]
      congr 1
      omega

private theorem lucas_compact (p b k : ℕ) (fs : List (ℕ × ℕ))
    (fac : p-1=(fs.map (fun a => a.1^a.2)).prod)
    (pr : ∀ a ∈ fs, a.1.Prime) (hsize : p < 2^k) :
    let F : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ f n =>
      let t := f (n/2)
      (t*t*(if n%2=0 then 1 else b))%p)
    F k (p-1) % p = 1 % p →
    fs.all (fun a => F k ((p-1)/a.1) % p != 1 % p) = true → p.Prime := by
  intro F full cut
  have castF := cast_powRem p b F (fun _ => rfl) (fun _ _ => rfl)
  apply lucas_primality p (b : ZMod p)
  · rw [←castF k (p-1) (by omega)]
    simpa using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr full
  · intro q hq hd
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have eq := (Nat.prime_dvd_prime_iff_eq hq (pr v hv)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    have le := Nat.div_le_self (p-1) v.1
    rw [←castF k ((p-1)/v.1) (by omega)]
    have hcut := (List.all_eq_true.mp cut) v hv
    intro contra
    have hm := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using contra)
    simpa [hm] using hcut

private theorem bp5153 : Nat.Prime 5153 := by
  apply lucas_compact 5153 5 13 [(2,5),(7,1),(23,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp5483 : Nat.Prime 5483 := by
  apply lucas_compact 5483 2 13 [(2,1),(2741,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp5737 : Nat.Prime 5737 := by
  apply lucas_compact 5737 5 13 [(2,3),(3,1),(239,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp5791 : Nat.Prime 5791 := by
  apply lucas_compact 5791 6 13 [(2,1),(3,1),(5,1),(193,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp6113 : Nat.Prime 6113 := by
  apply lucas_compact 6113 3 13 [(2,5),(191,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp6841 : Nat.Prime 6841 := by
  apply lucas_compact 6841 22 13 [(2,3),(3,2),(5,1),(19,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp8929 : Nat.Prime 8929 := by
  apply lucas_compact 8929 11 14 [(2,5),(3,2),(31,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp10313 : Nat.Prime 10313 := by
  apply lucas_compact 10313 3 14 [(2,3),(1289,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp13681 : Nat.Prime 13681 := by
  apply lucas_compact 13681 22 14 [(2,4),(3,2),(5,1),(19,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp15361 : Nat.Prime 15361 := by
  apply lucas_compact 15361 7 14 [(2,10),(3,1),(5,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp19777 : Nat.Prime 19777 := by
  apply lucas_compact 19777 11 15 [(2,6),(3,1),(103,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp20627 : Nat.Prime 20627 := by
  apply lucas_compact 20627 2 15 [(2,1),(10313,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact bp10313

private theorem bp20753 : Nat.Prime 20753 := by
  apply lucas_compact 20753 3 15 [(2,4),(1297,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp20897 : Nat.Prime 20897 := by
  apply lucas_compact 20897 3 15 [(2,5),(653,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp21341 : Nat.Prime 21341 := by
  apply lucas_compact 21341 2 15 [(2,2),(5,1),(11,1),(97,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp27361 : Nat.Prime 27361 := by
  apply lucas_compact 27361 7 15 [(2,5),(3,2),(5,1),(19,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp37057 : Nat.Prime 37057 := by
  apply lucas_compact 37057 5 16 [(2,6),(3,1),(193,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp38219 : Nat.Prime 38219 := by
  apply lucas_compact 38219 2 16 [(2,1),(97,1),(197,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp40879 : Nat.Prime 40879 := by
  apply lucas_compact 40879 6 16 [(2,1),(3,3),(757,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp41729 : Nat.Prime 41729 := by
  apply lucas_compact 41729 3 16 [(2,8),(163,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp41771 : Nat.Prime 41771 := by
  apply lucas_compact 41771 2 16 [(2,1),(5,1),(4177,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp43441 : Nat.Prime 43441 := by
  apply lucas_compact 43441 11 16 [(2,4),(3,1),(5,1),(181,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp48989 : Nat.Prime 48989 := by
  apply lucas_compact 48989 2 16 [(2,2),(37,1),(331,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp65537 : Nat.Prime 65537 := by
  apply lucas_compact 65537 3 17 [(2,16)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  subst v
  exact (by norm_num)

private theorem bp66701 : Nat.Prime 66701 := by
  apply lucas_compact 66701 3 17 [(2,2),(5,2),(23,1),(29,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp69439 : Nat.Prime 69439 := by
  apply lucas_compact 69439 3 17 [(2,1),(3,1),(71,1),(163,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp70313 : Nat.Prime 70313 := by
  apply lucas_compact 70313 3 17 [(2,3),(11,1),(17,1),(47,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp80513 : Nat.Prime 80513 := by
  apply lucas_compact 80513 3 17 [(2,7),(17,1),(37,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp92657 : Nat.Prime 92657 := by
  apply lucas_compact 92657 3 17 [(2,4),(5791,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact bp5791

private theorem bp115903 : Nat.Prime 115903 := by
  apply lucas_compact 115903 3 17 [(2,1),(3,2),(47,1),(137,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp120047 : Nat.Prime 120047 := by
  apply lucas_compact 120047 5 17 [(2,1),(193,1),(311,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp140627 : Nat.Prime 140627 := by
  apply lucas_compact 140627 2 18 [(2,1),(70313,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact bp70313

private theorem bp166081 : Nat.Prime 166081 := by
  apply lucas_compact 166081 19 18 [(2,6),(3,1),(5,1),(173,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp203617 : Nat.Prime 203617 := by
  apply lucas_compact 203617 13 18 [(2,5),(3,2),(7,1),(101,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp209333 : Nat.Prime 209333 := by
  apply lucas_compact 209333 2 18 [(2,2),(59,1),(887,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp356299 : Nat.Prime 356299 := by
  apply lucas_compact 356299 2 19 [(2,1),(3,1),(43,1),(1381,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp383521 : Nat.Prime 383521 := by
  apply lucas_compact 383521 11 19 [(2,5),(3,1),(5,1),(17,1),(47,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp415061 : Nat.Prime 415061 := by
  apply lucas_compact 415061 2 19 [(2,2),(5,1),(20753,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp20753

private theorem bp457229 : Nat.Prime 457229 := by
  apply lucas_compact 457229 2 19 [(2,2),(151,1),(757,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp509071 : Nat.Prime 509071 := by
  apply lucas_compact 509071 6 19 [(2,1),(3,1),(5,1),(71,1),(239,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp522827 : Nat.Prime 522827 := by
  apply lucas_compact 522827 2 19 [(2,1),(73,1),(3581,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp603131 : Nat.Prime 603131 := by
  apply lucas_compact 603131 2 20 [(2,1),(5,1),(11,1),(5483,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp5483

private theorem bp744721 : Nat.Prime 744721 := by
  apply lucas_compact 744721 33 20 [(2,4),(3,1),(5,1),(29,1),(107,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp782209 : Nat.Prime 782209 := by
  apply lucas_compact 782209 17 20 [(2,7),(3,2),(7,1),(97,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp1071241 : Nat.Prime 1071241 := by
  apply lucas_compact 1071241 7 21 [(2,3),(3,1),(5,1),(79,1),(113,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp1211489 : Nat.Prime 1211489 := by
  apply lucas_compact 1211489 3 21 [(2,5),(17,2),(131,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp1489441 : Nat.Prime 1489441 := by
  apply lucas_compact 1489441 11 21 [(2,5),(3,1),(5,1),(29,1),(107,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp2607359 : Nat.Prime 2607359 := by
  apply lucas_compact 2607359 29 22 [(2,1),(13,1),(17,2),(347,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp2643581 : Nat.Prime 2643581 := by
  apply lucas_compact 2643581 2 22 [(2,2),(5,1),(131,1),(1009,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp3299941 : Nat.Prime 3299941 := by
  apply lucas_compact 3299941 2 22 [(2,2),(3,5),(5,1),(7,1),(97,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp3308801 : Nat.Prime 3308801 := by
  apply lucas_compact 3308801 3 22 [(2,8),(5,2),(11,1),(47,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp4032409 : Nat.Prime 4032409 := by
  apply lucas_compact 4032409 7 22 [(2,3),(3,1),(19,1),(37,1),(239,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp4443181 : Nat.Prime 4443181 := by
  apply lucas_compact 4443181 10 23 [(2,2),(3,1),(5,1),(7,1),(71,1),(149,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp6925153 : Nat.Prime 6925153 := by
  apply lucas_compact 6925153 5 23 [(2,5),(3,1),(13,1),(31,1),(179,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp10272247 : Nat.Prime 10272247 := by
  apply lucas_compact 10272247 3 24 [(2,1),(3,1),(83,1),(20627,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp20627

private theorem bp11795239 : Nat.Prime 11795239 := by
  apply lucas_compact 11795239 6 24 [(2,1),(3,2),(7,1),(13,1),(19,1),(379,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp12062621 : Nat.Prime 12062621 := by
  apply lucas_compact 12062621 2 24 [(2,2),(5,1),(603131,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp603131

private theorem bp13762841 : Nat.Prime 13762841 := by
  apply lucas_compact 13762841 12 24 [(2,3),(5,1),(7,1),(13,1),(19,1),(199,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp15751691 : Nat.Prime 15751691 := by
  apply lucas_compact 15751691 2 24 [(2,1),(5,1),(17,1),(92657,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp92657

private theorem bp17504303 : Nat.Prime 17504303 := by
  apply lucas_compact 17504303 5 25 [(2,1),(229,1),(38219,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp38219

private theorem bp22253377 : Nat.Prime 22253377 := by
  apply lucas_compact 22253377 5 25 [(2,6),(3,1),(115903,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp115903

private theorem bp31722973 : Nat.Prime 31722973 := by
  apply lucas_compact 31722973 5 25 [(2,2),(3,1),(2643581,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp2643581

private theorem bp41088989 : Nat.Prime 41088989 := by
  apply lucas_compact 41088989 2 26 [(2,2),(10272247,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (by norm_num)
  · exact bp10272247

private theorem bp54788053 : Nat.Prime 54788053 := by
  apply lucas_compact 54788053 5 26 [(2,2),(3,1),(11,1),(415061,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp415061

private theorem bp59170049 : Nat.Prime 59170049 := by
  apply lucas_compact 59170049 3 26 [(2,8),(7,2),(53,1),(89,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp119782433 : Nat.Prime 119782433 := by
  apply lucas_compact 119782433 3 27 [(2,5),(7,1),(11,1),(173,1),(281,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp173624569 : Nat.Prime 173624569 := by
  apply lucas_compact 173624569 7 28 [(2,3),(3,1),(13,1),(97,1),(5737,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact bp5737

private theorem bp231388057 : Nat.Prime 231388057 := by
  apply lucas_compact 231388057 5 28 [(1071241,1),(3,3),(2,3)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact bp1071241
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp286314449 : Nat.Prime 286314449 := by
  apply lucas_compact 286314449 3 29 [(257,1),(29,1),(7,4),(2,4)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp328728319 : Nat.Prime 328728319 := by
  apply lucas_compact 328728319 3 29 [(54788053,1),(3,1),(2,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact bp54788053
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp609912029 : Nat.Prime 609912029 := by
  apply lucas_compact 609912029 2 30 [(2281,1),(103,1),(59,1),(11,1),(2,2)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp1849934249 : Nat.Prime 1849934249 := by
  apply lucas_compact 1849934249 3 31 [(2927,1),(397,1),(199,1),(2,3)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp1869149729 : Nat.Prime 1869149729 := by
  apply lucas_compact 1869149729 3 31 [(269,1),(241,1),(53,1),(17,1),(2,5)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp2139127681 : Nat.Prime 2139127681 := by
  apply lucas_compact 2139127681 14 31 [(65537,1),(17,1),(5,1),(3,1),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact bp65537
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp4278255361 : Nat.Prime 4278255361 := by
  apply lucas_compact 4278255361 23 32 [(65537,1),(17,1),(5,1),(3,1),(2,8)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact bp65537
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp7889479657 : Nat.Prime 7889479657 := by
  apply lucas_compact 7889479657 5 33 [(328728319,1),(3,1),(2,3)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact bp328728319
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp14254355329 : Nat.Prime 14254355329 := by
  apply lucas_compact 14254355329 13 34 [(522827,1),(71,1),(3,1),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact bp522827
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp23913791599 : Nat.Prime 23913791599 := by
  apply lucas_compact 23913791599 3 35 [(41088989,1),(97,1),(3,1),(2,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact bp41088989
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp30003977429 : Nat.Prime 30003977429 := by
  apply lucas_compact 30003977429 2 35 [(66701,1),(1051,1),(107,1),(2,2)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact bp66701
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp33137243899 : Nat.Prime 33137243899 := by
  apply lucas_compact 33137243899 2 35 [(4443181,1),(113,1),(11,1),(3,1),(2,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact bp4443181
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp35790914947 : Nat.Prime 35790914947 := by
  apply lucas_compact 35790914947 2 36 [(15361,1),(431,1),(53,1),(17,1),(3,1),(2,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp15361
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp43717618369 : Nat.Prime 43717618369 := by
  apply lucas_compact 43717618369 7 36 [(3299941,1),(23,1),(3,2),(2,6)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact bp3299941
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp67878331813 : Nat.Prime 67878331813 := by
  apply lucas_compact 67878331813 5 36 [(13762841,1),(137,1),(3,2),(2,2)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact bp13762841
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp131101681409 : Nat.Prime 131101681409 := by
  apply lucas_compact 131101681409 3 37 [(4032409,1),(127,1),(2,8)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact bp4032409
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp286297736737 : Nat.Prime 286297736737 := by
  apply lucas_compact 286297736737 7 39 [(43441,1),(79,2),(11,1),(3,1),(2,5)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact bp43441
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp457024161409 : Nat.Prime 457024161409 := by
  apply lucas_compact 457024161409 11 39 [(457229,1),(137,1),(19,1),(3,1),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact bp457229
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp934309676929 : Nat.Prime 934309676929 := by
  apply lucas_compact 934309676929 11 40 [(17504303,1),(139,1),(3,1),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact bp17504303
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp12239719573537 : Nat.Prime 12239719573537 := by
  apply lucas_compact 12239719573537 5 44 [(140627,1),(41,1),(13,1),(7,1),(3,6),(2,5)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp140627
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp17599749180031 : Nat.Prime 17599749180031 := by
  apply lucas_compact 17599749180031 3 45 [(286314449,1),(683,1),(5,1),(3,2),(2,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact bp286314449
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp20481089189573 : Nat.Prime 20481089189573 := by
  apply lucas_compact 20481089189573 2 45 [(7889479657,1),(59,1),(11,1),(2,2)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact bp7889479657
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp39654649898881 : Nat.Prime 39654649898881 := by
  apply lucas_compact 39654649898881 11 46 [(11795239,1),(103,1),(17,1),(5,1),(3,1),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp11795239
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp981444652784527 : Nat.Prime 981444652784527 := by
  apply lucas_compact 981444652784527 5 50 [(509071,1),(48989,1),(937,1),(7,1),(3,1),(2,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp509071
  · exact bp48989
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp2692629810207157 : Nat.Prime 2692629810207157 := by
  apply lucas_compact 2692629810207157 2 52 [(1869149729,1),(120047,1),(3,1),(2,2)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact bp1869149729
  · exact bp120047
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp2024020769633129857 : Nat.Prime 2024020769633129857 := by
  apply lucas_compact 2024020769633129857 5 61 [(21341,1),(20897,1),(907,1),(157,1),(83,1),(3,1),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp21341
  · exact bp20897
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp32871186029052837857 : Nat.Prime 32871186029052837857 := by
  apply lucas_compact 32871186029052837857 3 65 [(31722973,1),(209333,1),(163,1),(73,1),(13,1),(2,5)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp31722973
  · exact bp209333
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  apply lucas_compact 3508428556083287152033 5 72 [(15751691,1),(2607359,1),(151,1),(83,1),(71,1),(3,1),(2,5)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp15751691
  · exact bp2607359
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  apply lucas_compact 25342605037666235678081 3 75 [(231388057,1),(69439,1),(41771,1),(59,1),(5,1),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp231388057
  · exact bp69439
  · exact bp41771
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp127686990171183173306497 : Nat.Prime 127686990171183173306497 := by
  apply lucas_compact 127686990171183173306497 5 77 [(17599749180031,1),(193,1),(149,1),(73,1),(3,3),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp17599749180031
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp255373980342366346612993 : Nat.Prime 255373980342366346612993 := by
  apply lucas_compact 255373980342366346612993 5 78 [(17599749180031,1),(193,1),(149,1),(73,1),(3,3),(2,8)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp17599749180031
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  apply lucas_compact 406910649418155548474076559 3 89 [(39654649898881,1),(30003977429,1),(19,1),(3,2),(2,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact bp39654649898881
  · exact bp30003977429
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  apply lucas_compact 9864985215783886392970452961 22 93 [(22253377,1),(65537,1),(673,1),(241,1),(193,1),(97,1),(17,1),(13,1),(7,1),(5,1),(3,2),(2,5)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp22253377
  · exact bp65537
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  apply lucas_compact 17547835073985096343806660481 11 94 [(33137243899,1),(356299,1),(2687,1),(881,1),(109,1),(5,1),(3,2),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp33137243899
  · exact bp356299
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  apply lucas_compact 19729970431567772785940905921 22 94 [(22253377,1),(65537,1),(673,1),(241,1),(193,1),(97,1),(17,1),(13,1),(7,1),(5,1),(3,2),(2,6)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp22253377
  · exact bp65537
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  apply lucas_compact 39459940863135545571881811841 23 95 [(22253377,1),(65537,1),(673,1),(241,1),(193,1),(97,1),(17,1),(13,1),(7,1),(5,1),(3,2),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp22253377
  · exact bp65537
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  apply lucas_compact 78919881726271091143763623681 47 96 [(22253377,1),(65537,1),(673,1),(241,1),(193,1),(97,1),(17,1),(13,1),(7,1),(5,1),(3,2),(2,8)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp22253377
  · exact bp65537
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp128272710617725286334033004951 : Nat.Prime 128272710617725286334033004951 := by
  apply lucas_compact 128272710617725286334033004951 3 97 [(981444652784527,1),(1849934249,1),(157,1),(5,2),(3,2),(2,1)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp981444652784527
  · exact bp1849934249
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp53058511043237064262021661839681 : Nat.Prime 53058511043237064262021661839681 := by
  apply lucas_compact 53058511043237064262021661839681 19 106 [(35790914947,1),(173624569,1),(1381,1),(677,1),(151,1),(7,1),(5,1),(3,3),(2,6)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp35790914947
  · exact bp173624569
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp314001128134468111824455232504871308929 : Nat.Prime 314001128134468111824455232504871308929 := by
  apply lucas_compact 314001128134468111824455232504871308929 3 128 [(2692629810207157,1),(20481089189573,1),(4637,1),(181,1),(53,1),(2,7)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp2692629810207157
  · exact bp20481089189573
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp109857033950628973150800380121227622775122904993 : Nat.Prime 109857033950628973150800380121227622775122904993 := by
  apply lucas_compact 109857033950628973150800380121227622775122904993 5 157 [(128272710617725286334033004951,1),(67878331813,1),(787,1),(167,1),(3,1),(2,5)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp128272710617725286334033004951
  · exact bp67878331813
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem bp1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  apply lucas_compact 1035817877926014488587133818491976759389034764353 3 160 [(406910649418155548474076559,1),(23913791599,1),(40879,1),(61,1),(29,1),(23,1),(2,6)] (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bp406910649418155548474076559
  · exact bp23913791599
  · exact bp40879
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem binCut3 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*3)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 97 (by norm_num) (by decide) (by decide +kernel)
  exact (by decide : ¬607 ≤ 97) (good 97 h0).1

private theorem binCut5 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*5)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 4278255361 bp4278255361 (by decide) (by decide +kernel)
  have h1 := step 4278255361 h0 2139127681 bp2139127681 (by decide) (by decide)
  have h2 := step 2139127681 h1 101 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 101) (good 101 h2).1

private theorem binCut7 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*7)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 5153 bp5153 (by decide) (by decide +kernel)
  exact (good 5153 h0).2.2.1 (by decide)

private theorem binCut11 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*11)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 119782433 bp119782433 (by decide) (by decide +kernel)
  exact (good 119782433 h0).2.2.1 (by decide)

private theorem binCut13 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*13)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 78919881726271091143763623681 bp78919881726271091143763623681 (by decide) (by decide +kernel)
  have h1 := step 78919881726271091143763623681 h0 39459940863135545571881811841 bp39459940863135545571881811841 (by decide) (by decide)
  have h2 := step 39459940863135545571881811841 h1 19729970431567772785940905921 bp19729970431567772785940905921 (by decide) (by decide)
  have h3 := step 19729970431567772785940905921 h2 9864985215783886392970452961 bp9864985215783886392970452961 (by decide) (by decide)
  have h4 := step 9864985215783886392970452961 h3 11 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 11) (good 11 h4).1

private theorem binCut17 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*17)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 383521 bp383521 (by decide) (by decide +kernel)
  have h1 := step 383521 h0 113 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 113) (good 113 h1).1

private theorem binCut19 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*19)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 27361 bp27361 (by decide) (by decide +kernel)
  have h1 := step 27361 h0 13681 bp13681 (by decide) (by decide)
  have h2 := step 13681 h1 6841 bp6841 (by decide) (by decide)
  have h3 := step 6841 h2 11 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 11) (good 11 h3).1

private theorem binCut23 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*23)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 43717618369 bp43717618369 (by decide) (by decide +kernel)
  exact (good 43717618369 h0).2.2.2.1 (by decide)

private theorem binCut29 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*29)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 929 (by norm_num) (by decide) (by decide +kernel)
  exact (good 929 h0).2.2.1 (by decide)

private theorem binCut31 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*31)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 8929 bp8929 (by decide) (by decide +kernel)
  exact (good 8929 h0).2.2.2.1 (by decide)

private theorem binCut37 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*37)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 80513 bp80513 (by decide) (by decide +kernel)
  exact (good 80513 h0).2.2.1 (by decide)

private theorem binCut41 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*41)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 12239719573537 bp12239719573537 (by decide) (by decide +kernel)
  have h1 := step 12239719573537 h0 83 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 83) (good 83 h1).1

private theorem binCut43 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*43)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 4129 (by norm_num) (by decide) (by decide +kernel)
  exact (good 4129 h0).2.2.2.1 (by decide)

private theorem binCut47 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*47)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 3308801 bp3308801 (by decide) (by decide +kernel)
  exact (good 3308801 h0).2.2.1 (by decide)

private theorem binCut53 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*53)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 1697 (by norm_num) (by decide) (by decide +kernel)
  exact (good 1697 h0).2.2.1 (by decide)

private theorem binCut59 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*59)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 25342605037666235678081 bp25342605037666235678081 (by decide) (by decide +kernel)
  exact (good 25342605037666235678081 h0).2.2.1 (by decide)

private theorem binCut61 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*61)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 1035817877926014488587133818491976759389034764353 bp1035817877926014488587133818491976759389034764353 (by decide) (by decide +kernel)
  exact (good 1035817877926014488587133818491976759389034764353 h0).2.2.1 (by decide)

private theorem binCut67 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*67)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 4289 (by norm_num) (by decide) (by decide +kernel)
  exact (good 4289 h0).2.2.1 (by decide)

private theorem binCut71 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*71)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 14254355329 bp14254355329 (by decide) (by decide +kernel)
  exact (good 14254355329 h0).2.2.2.1 (by decide)

private theorem binCut73 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*73)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 32871186029052837857 bp32871186029052837857 (by decide) (by decide +kernel)
  exact (good 32871186029052837857 h0).2.2.1 (by decide)

private theorem binCut79 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*79)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 286297736737 bp286297736737 (by decide) (by decide +kernel)
  have h1 := step 286297736737 h0 13 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 13) (good 13 h1).1

private theorem binCut83 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*83)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 3508428556083287152033 bp3508428556083287152033 (by decide) (by decide +kernel)
  have h1 := step 3508428556083287152033 h0 12062621 bp12062621 (by decide) (by decide)
  exact (good 12062621 h1).2.2.1 (by decide)

private theorem binCut89 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*89)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 59170049 bp59170049 (by decide) (by decide +kernel)
  exact (good 59170049 h0).2.2.1 (by decide)

private theorem binCut97 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*97)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 782209 bp782209 (by decide) (by decide +kernel)
  exact (good 782209 h0).2.2.2.1 (by decide)

private theorem binCut101 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*101)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 203617 bp203617 (by decide) (by decide +kernel)
  have h1 := step 203617 h0 61 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 61) (good 61 h1).1

private theorem binCut103 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*103)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 19777 bp19777 (by decide) (by decide +kernel)
  have h1 := step 19777 h0 11 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 11) (good 11 h1).1

private theorem binCut107 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*107)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 1489441 bp1489441 (by decide) (by decide +kernel)
  have h1 := step 1489441 h0 744721 bp744721 (by decide) (by decide)
  have h2 := step 744721 h1 11 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 11) (good 11 h2).1

private theorem binCut109 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*109)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 17547835073985096343806660481 bp17547835073985096343806660481 (by decide) (by decide +kernel)
  have h1 := step 17547835073985096343806660481 h0 11 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 11) (good 11 h1).1

private theorem binCut113 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*113)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 3617 (by norm_num) (by decide) (by decide +kernel)
  exact (good 3617 h0).2.2.1 (by decide)

private theorem binCut127 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*127)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 131101681409 bp131101681409 (by decide) (by decide +kernel)
  exact (good 131101681409 h0).2.2.1 (by decide)

private theorem binCut131 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*131)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 1211489 bp1211489 (by decide) (by decide +kernel)
  exact (good 1211489 h0).2.2.1 (by decide)

private theorem binCut137 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*137)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 457024161409 bp457024161409 (by decide) (by decide +kernel)
  exact (good 457024161409 h0).2.2.2.1 (by decide)

private theorem binCut139 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*139)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 934309676929 bp934309676929 (by decide) (by decide +kernel)
  exact (good 934309676929 h0).2.2.2.1 (by decide)

private theorem binCut149 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*149)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 255373980342366346612993 bp255373980342366346612993 (by decide) (by decide +kernel)
  have h1 := step 255373980342366346612993 h0 127686990171183173306497 bp127686990171183173306497 (by decide) (by decide)
  have h2 := step 127686990171183173306497 h1 13 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 13) (good 13 h2).1

private theorem binCut151 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*151)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 53058511043237064262021661839681 bp53058511043237064262021661839681 (by decide) (by decide +kernel)
  have h1 := step 53058511043237064262021661839681 h0 609912029 bp609912029 (by decide) (by decide)
  exact (good 609912029 h1).2.2.1 (by decide)

private theorem binCut157 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*157)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 2024020769633129857 bp2024020769633129857 (by decide) (by decide +kernel)
  have h1 := step 2024020769633129857 h0 167 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 167) (good 167 h1).1

private theorem binCut163 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*163)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 41729 bp41729 (by decide) (by decide +kernel)
  exact (good 41729 h0).2.2.1 (by decide)

private theorem binCut167 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*167)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 109857033950628973150800380121227622775122904993 bp109857033950628973150800380121227622775122904993 (by decide) (by decide +kernel)
  exact (good 109857033950628973150800380121227622775122904993 h0).2.2.2.2 (by decide)

private theorem binCut173 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*173)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 166081 bp166081 (by decide) (by decide +kernel)
  exact (good 166081 h0).2.2.2.2 (by decide)

private theorem binCut179 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*179)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 6925153 bp6925153 (by decide) (by decide +kernel)
  have h1 := step 6925153 h0 17 (by norm_num) (by decide) (by decide)
  exact (by decide : ¬607 ≤ 17) (good 17 h1).1

private theorem binCut181 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*181)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 314001128134468111824455232504871308929 bp314001128134468111824455232504871308929 (by decide) (by decide +kernel)
  exact (good 314001128134468111824455232504871308929 h0).2.2.1 (by decide)

private theorem binCut191 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*191)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 6113 bp6113 (by decide) (by decide +kernel)
  exact (good 6113 h0).2.2.1 (by decide)

private theorem binCut193 (U : Finset ℕ) (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*193)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have h0 := seed 37057 bp37057 (by decide) (by decide +kernel)
  exact (good 37057 h0).2.2.2.2 (by decide)

theorem exclude_small_binary_prime (U : Finset ℕ) (q : ℕ)
    (hq : q.Prime) (ho : 2 < q) (hb : q ≤ 193)
    (seed : ∀ p : ℕ, p.Prime → p ∉ ({2,31,223,257,607}:Finset ℕ) → p ∣ 2^(8*q)+1 → p ∈ U)
    (step : ∀ p ∈ U, ∀ t : ℕ, t.Prime → t ∉ ({2,31,223,257,607}:Finset ℕ) → t ∣ p+1 → t ∈ U)
    (good : ∀ p ∈ U, 607 ≤ p ∧ p ≠ 991 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) : False := by
  have cover : ∀ i : Fin 194, i.val.Prime → 2 < i.val → i.val ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193] : List ℕ) := by decide +kernel
  have h := cover ⟨q, by omega⟩ hq ho
  change q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193] : List ℕ) at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact binCut3 U seed step good
  · exact binCut5 U seed step good
  · exact binCut7 U seed step good
  · exact binCut11 U seed step good
  · exact binCut13 U seed step good
  · exact binCut17 U seed step good
  · exact binCut19 U seed step good
  · exact binCut23 U seed step good
  · exact binCut29 U seed step good
  · exact binCut31 U seed step good
  · exact binCut37 U seed step good
  · exact binCut41 U seed step good
  · exact binCut43 U seed step good
  · exact binCut47 U seed step good
  · exact binCut53 U seed step good
  · exact binCut59 U seed step good
  · exact binCut61 U seed step good
  · exact binCut67 U seed step good
  · exact binCut71 U seed step good
  · exact binCut73 U seed step good
  · exact binCut79 U seed step good
  · exact binCut83 U seed step good
  · exact binCut89 U seed step good
  · exact binCut97 U seed step good
  · exact binCut101 U seed step good
  · exact binCut103 U seed step good
  · exact binCut107 U seed step good
  · exact binCut109 U seed step good
  · exact binCut113 U seed step good
  · exact binCut127 U seed step good
  · exact binCut131 U seed step good
  · exact binCut137 U seed step good
  · exact binCut139 U seed step good
  · exact binCut149 U seed step good
  · exact binCut151 U seed step good
  · exact binCut157 U seed step good
  · exact binCut163 U seed step good
  · exact binCut167 U seed step good
  · exact binCut173 U seed step good
  · exact binCut179 U seed step good
  · exact binCut181 U seed step good
  · exact binCut191 U seed step good
  · exact binCut193 U seed step good

end BinaryNumerics

-- Erdős 1052, the 257 component with index greater than 1000.
-- Eliminate every exponent a for which a/8 has a prime factor below 197.
-- The remaining prime and composite multipliers have different size bounds.
def H1 : Prop := ∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 31+8*s 223+10*s 607
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (23-L,4196191/(31^s 31*223^s 223*607^s 607))
    let e := j+s 257
    let d := (257^j).log2
    ∃ g : ℕ, ∀ (m : ℕ) (U : Finset ℕ),
    let a := 8*m
    197 ≤ m → m.Prime →
    1000<j → ((e%2048=1024 → ∀m∈({3,13,17,19,23,29,49}:Finset ℕ), ¬m∣e) ∧
     (2^20∣e → 2^22∣e) ∧ (2^24∣e → 2^25∣e)) →
    d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    Disjoint U V → 607∉U∪V → 991∉U∪V → (∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r) →
    (((U.sort (· ≤ ·)).zip (U.sort (· ≤ ·)).tail).filter (fun xy => decide (¬xy.1 ∣ xy.2+1))).length ≤ g

def H2 : Prop := ∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 31+8*s 223+10*s 607
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (23-L,4196191/(31^s 31*223^s 223*607^s 607))
    let e := j+s 257
    let d := (257^j).log2
    ∃ g : ℕ, ∀ (m : ℕ) (U : Finset ℕ),
    let a := 8*m
    38809 ≤ m → ¬m.Prime → (∀ q : ℕ, q.Prime → q ∣ m → 197 ≤ q) →
    1000<j → ((e%2048=1024 → ∀m∈({3,13,17,19,23,29,49}:Finset ℕ), ¬m∣e) ∧
     (2^20∣e → 2^22∣e) ∧ (2^24∣e → 2^25∣e)) →
    d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    Disjoint U V → 607∉U∪V → 991∉U∪V → (∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r) →
    (((U.sort (· ≤ ·)).zip (U.sort (· ≤ ·)).tail).filter (fun xy => decide (¬xy.1 ∣ xy.2+1))).length ≤ g

theorem prime_or_rough_square {m : ℕ} (hm : 1 < m)
    (rough : ∀ q : ℕ, q.Prime → q ∣ m → 197 ≤ q) :
    (197 ≤ m ∧ m.Prime) ∨ (38809 ≤ m ∧ ¬m.Prime) := by
  by_cases hp : m.Prime
  · exact Or.inl ⟨rough m hp (dvd_refl m), hp⟩
  · have hfac := rough m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hp
    exact Or.inr ⟨(Nat.pow_le_pow_left hfac 2).trans hsq, hp⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1.H4 := by
  intro hp hc V
  obtain ⟨b, hp⟩ := hp V
  obtain ⟨c, hc⟩ := hc V
  refine ⟨max b c, ?_⟩
  intro a U hj hr ha hda h488 he hemod hje hdis h607 h991 hpr hquota hw hbinary hcomp
  let m := a / 8
  have ham : 8*m=a := by dsimp [m]; omega
  have hm : m > 1 := by
    dsimp [m]
    omega
  have rough : ∀ q : ℕ, q.Prime → q ∣ m → 197 ≤ q := by
    intro q hq hdiv
    by_contra! hs
    have upper : ∀ i : Fin 197, i.val.Prime → i.val ≤ 193 := by decide +kernel
    have hle : q ≤ 193 := upper ⟨q,hs⟩ hq
    have htwo := hq.two_le
    have ho : 2 < q := by
      by_contra! small
      have eq : q = 2 := by omega
      subst q
      omega
    obtain ⟨seed, step, good⟩ := BinaryBridge.available ha hdiv h991 hpr hw hbinary
    exact BinaryNumerics.exclude_small_binary_prime U q hq ho hle seed step good
  rcases prime_or_rough_square hm rough with ⟨lo,prime⟩ | ⟨lo,comp⟩
  · apply (Nat.le_max_left b c).trans'
    simpa only [ham] using (hp m U lo prime hj hr (ham.symm ▸ hda) (ham.symm ▸ h488)
      he hemod hje hdis h607 h991 hpr hquota hw (ham.symm ▸ hbinary) hcomp)
  · apply (Nat.le_max_right b c).trans'
    simpa only [ham] using (hc m U lo comp rough hj hr (ham.symm ▸ hda) (ham.symm ▸ h488)
      he hemod hje hdis h607 h991 hpr hquota hw (ham.symm ▸ hbinary) hcomp)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1_H4_R3
