import OMAStatements.S_mo_311650

namespace OMA.R_mo_311650_R1
open Finset OMA.S_mo_311650

/-- Nicolas's quantitative margin on primorials and the converse of his
primorial criterion. The forward estimate follows from (1.7) of Nicolas,
Small values of the Euler function and the Riemann hypothesis. -/
def H1 : Prop :=
  let P := fun k : ℕ => ∏ i ∈ range k,Nat.nth Nat.Prime i
  let M := fun n : ℕ => Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)
  (RiemannHypothesis → ∀ k : ℕ, 2 ≤ k →
    ((P k).totient : ℝ) / P k * (1+1/(Nat.nth Nat.Prime (k-1):ℝ)) * M (P k) < 1) ∧
  ((∀ k : ℕ, 2 ≤ k → ((P k).totient : ℝ) / P k * M (P k) < 1) → RiemannHypothesis)

/-- Arithmetic comparison for the distinct prime divisors of an arbitrary
integer with those of the first primorial at least as large. -/
def H2 : Prop := ∀ n : ℕ, 2 < n →
  let k := s n
  let P := ∏ i ∈ range k, Nat.nth Nat.Prime i
  (n.totient : ℝ) / n ≤ (2:ℝ)^((k:ℤ)-n.primeFactors.card) *
    ((P.totient:ℝ)/P*(1+1/(Nat.nth Nat.Prime (k-1):ℝ)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_311650.main := by
  classical
  let P (k : ℕ) := ∏ i ∈ range k, Nat.nth Nat.Prime i
  let M (n : ℕ) := Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)
  have pr (i : ℕ) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pos (k : ℕ) : 0 < P k := prod_pos (fun i _ => (pr i).pos)
  have mono : StrictMono P := strictMono_nat_of_lt_succ fun k => by
    change P k < ∏ i ∈ range (k+1), Nat.nth Nat.Prime i
    rw [prod_range_succ]
    exact lt_mul_of_one_lt_right (pos k) (pr k).one_lt
  have covers (n : ℕ) : n ≤ P (s n) :=
    Nat.sInf_mem (s := {k | n ≤ P k}) ⟨n,mono.le_apply⟩
  have index (k : ℕ) : s (P k)=k := le_antisymm
    (Nat.sInf_le (s:={j | P k≤P j}) (show P k ≤ P k from le_rfl)) (mono.le_iff_le.mp (covers (P k)))
  have card (k : ℕ) : (P k).primeFactors.card=k := by
    let T := (range k).image (Nat.nth Nat.Prime)
    have pf : ∀ p∈T,p.Prime := by
      intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact pr i
    have eq : ∏ p∈T,p=P k := prod_image (fun _ _ _ _ h => inc.injective h)
    rw [←eq,Nat.primeFactors_prod pf,card_image_of_injective _ inc.injective,card_range]
  have one : P 1 = 2 := by simp [P,Nat.nth_prime_zero_eq_two]
  have large (k : ℕ) (hk : 2≤k) : 2<P k := one ▸ mono (show 1<k by omega)
  have mpos (n : ℕ) (hn : 2<n) : 0<M n := by
    apply mul_pos (Real.exp_pos _) (Real.log_pos _)
    apply (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ)<n)).mpr
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast (show 3≤n by omega))
  intro h1 h2
  constructor
  · intro rh n hn
    let k := s n
    have k2 : 2≤k := by
      by_contra! small
      have upper := (covers n).trans (mono.monotone (show s n≤1 by omega))
      omega
    let f := ((P k).totient:ℝ)/P k*(1+1/(Nat.nth Nat.Prime (k-1):ℝ))
    let w := (2:ℝ)^((k:ℤ)-n.primeFactors.card)
    have rel : (n.totient:ℝ)/n≤w*f := h2 n hn
    have margin : f*M (P k)<1 := h1.1 rh k k2
    have non : 0≤f := by dsimp [f]; positivity
    have wp : 0<w := by dsimp [w]; positivity
    have mm : M n≤M (P k) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1<n by omega)))
        (Real.log_le_log (by positivity) (by exact_mod_cast covers n))
    have hh : (n.totient:ℝ)/n*M n < w := calc
      _ ≤ (w*f)*M n := mul_le_mul_of_nonneg_right rel (mpos n hn).le
      _ ≤ (w*f)*M (P k) := mul_le_mul_of_nonneg_left mm (mul_nonneg wp.le non)
      _ < w := by simpa [mul_assoc] using mul_lt_mul_of_pos_left margin wp
    apply (lt_div_iff₀ (mpos n hn)).mpr
    have tmp := (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp
      (show (n.totient:ℝ)*M n/n<w by simpa only [div_mul_eq_mul_div] using hh)
    simpa [w,k,mul_comm] using tmp
  · intro all
    apply h1.2
    intro k hk
    have enough := large k hk
    have h := all (P k) enough
    rw [index,card,sub_self,zpow_zero,mul_one] at h
    have hm := (lt_div_iff₀ (mpos (P k) enough)).mp h
    rw [div_mul_eq_mul_div]
    exact (div_lt_one (by exact_mod_cast pos k : (0:ℝ)<P k)).mpr hm

end OMA.R_mo_311650_R1
