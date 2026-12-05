import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1

/-! The recursive prime forest and its valuation homomorphism are from the companion
reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R1. We split its labels into an
even part and an odd part, and prove the product identity by strong induction. -/

namespace ExpansionLabels

theorem half_eq {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p) :
    1+p = 2*((1+p)/2) := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  omega

theorem forest_exists : ∃ T : ℕ →* ℕ, T 2 = 2 ∧
    (∀ n, n ≠ 0 → T n ≠ 0) ∧
    ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p) := by
  let step (p : ℕ) (child : ∀ q : ℕ, q < p → ℕ+) : ℕ+ :=
    if h : 3 ≤ p then
      ⟨p, by omega⟩ * 2 *
        (((1+p)/2).primeFactorsList.attach.map (fun q =>
          child q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega))).prod
    else 2
  let w : ℕ → ℕ+ := Nat.lt_wfRel.wf.fix step
  have hw (p : ℕ) : w p = step p (fun q _ => w q) :=
    WellFounded.fix_eq _ _ _
  let t (n : ℕ) : ℕ := if n = 0 then 0 else ((n.primeFactorsList.map w).prod : ℕ+)
  let T : ℕ →* ℕ := {
    toFun := t
    map_one' := by simp [t]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [t,ha]
      by_cases hb : b = 0
      · simp [t,hb]
      simp only [t, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]
      simp }
  have hprime (p : ℕ) (hp : Nat.Prime p) : T p = (w p : ℕ) := by
    change t p = _
    simp [t,hp.ne_zero,Nat.primeFactorsList_prime hp]
  have htwo : T 2 = 2 := by
    rw [hprime 2 Nat.prime_two, hw]
    rfl
  refine ⟨T,htwo,?_,?_⟩
  · intro n hn
    change t n ≠ 0
    simp [t,hn]
  · intro p hp h
    have hh : (1+p)/2 ≠ 0 := by omega
    conv_rhs => rw [half_eq hp h, map_mul, htwo]
    rw [hprime p hp, hw]
    simp only [step, dif_pos h, List.attach_map_val, PNat.mul_coe]
    change _ = p * (2 * t ((1+p)/2))
    simp only [t,if_neg hh]
    exact Nat.mul_assoc p 2 _

theorem valuation_test (T : ℕ →* ℕ) (hnz : ∀ n, n ≠ 0 → T n ≠ 0) (r : ℕ) :
    ∃ g : ℕ →* ℕ, ∀ n, n ≠ 0 → g n = 2 ^ (T n).factorization r := by
  let g (n : ℕ) := if n = 0 then 0 else 2 ^ (T n).factorization r
  refine ⟨{ toFun := g, map_one' := by simp [g], map_mul' := ?_ }, ?_⟩
  · intro a b
    by_cases ha : a = 0
    · simp [g,ha]
    by_cases hb : b = 0
    · simp [g,hb]
    simp [g,ha,hb,mul_ne_zero ha hb, Nat.factorization_mul (hnz _ ha) (hnz _ hb),pow_add]
  · intro n hn
    exact if_neg hn

def shifted (n : ℕ) := n.factorization.prod fun p k => (1 + p)^k

lemma shifted_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    shifted (x*y) = shifted x * shifted y := by
  simp only [shifted, Nat.factorization_mul hx hy]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma shifted_prime {p : ℕ} (hp : p.Prime) : shifted p = 1+p := by
  simp [shifted, hp.factorization]

end ExpansionLabels

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1.H1 := by
  classical
  obtain ⟨T, ht, hnz, hodd⟩ := ExpansionLabels.forest_exists
  obtain ⟨F, hf⟩ := ExpansionLabels.valuation_test T hnz 2
  let D : ℕ →* ℕ := {
    toFun := fun n => ordCompl[2] (T n)
    map_one' := by simp
    map_mul' := by intro x y; simp only [map_mul, Nat.ordCompl_mul] }
  have hf2 : F 2 = 2 := by rw [hf 2 (by decide), ht]; simp [Nat.prime_two.factorization]
  have hd2 : D 2 = 1 := by change ordCompl[2] (T 2) = 1; rw [ht]; norm_num [Nat.prime_two.factorization]
  have dpos {n : ℕ} (hn : n ≠ 0) : D n ≠ 0 := (Nat.ordCompl_pos 2 (hnz n hn)).ne'
  have step (q : ℕ) (hq : q.Prime) (h : 3 ≤ q) :
      F q = F (1+q) ∧ D q = q * D (1+q) := by
    have hq2 : ¬ 2 ∣ q := (hq.odd_of_ne_two (by omega)).not_two_dvd_nat
    constructor
    · rw [hf q hq.ne_zero, hf (1+q) (by omega), hodd q hq h,
          Nat.factorization_mul hq.ne_zero (hnz _ (by omega))]
      simp [Nat.factorization_eq_zero_of_not_dvd hq2]
    · change ordCompl[2] (T q) = q * ordCompl[2] (T (1+q))
      rw [hodd q hq h, Nat.ordCompl_mul,
          (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q Nat.prime_two).2 (Or.inr hq2)]
  refine ⟨F,D,hf2,hd2,step,?_⟩
  intro n hn
  have oddD : Odd (D n) := by
    have hh : ¬ 2 ∣ D n := Nat.not_dvd_ordCompl Nat.prime_two (hnz n hn.ne')
    exact Nat.odd_iff.mpr (by omega)
  refine ⟨oddD, (T n).factorization 2, hf n hn.ne', ?_⟩
  change n * ExpansionLabels.shifted (D n) = _ * D n
  rw [← hf n hn.ne']
  let P (x : ℕ) := x * ExpansionLabels.shifted (D x) = F x * D x
  have mulP {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (px : P x) (py : P y) : P (x*y) := by
    dsimp only [P] at *
    rw [map_mul, map_mul, ExpansionLabels.shifted_mul (dpos hx) (dpos hy)]
    calc
      _ = (x * ExpansionLabels.shifted (D x)) * (y * ExpansionLabels.shifted (D y)) := by ring
      _ = _ := by rw [px,py]; ring
  have p1 : P 1 := by simp [P, ExpansionLabels.shifted]
  have p2 : P 2 := by simp [P, hf2, hd2, ExpansionLabels.shifted]
  clear oddD
  change P n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 2
    · interval_cases n <;> simp_all
    by_cases hp : n.Prime
    · have hodd := step n hp (by omega)
      have half := ExpansionLabels.half_eq hp (by omega)
      have hhalf : 0 < (1+n)/2 := by omega
      have ps : P (1+n) := by
        rw [half]
        exact mulP (by decide : 2 ≠ 0) hhalf.ne' p2 (ih _ (by omega) hhalf)
      change (1+n) * ExpansionLabels.shifted (D (1+n)) = _ at ps
      change n * ExpansionLabels.shifted (D n) = F n * D n
      rw [hodd.1,hodd.2,ExpansionLabels.shifted_mul hp.ne_zero (dpos (by omega)),ExpansionLabels.shifted_prime hp]
      calc
        _ = n * ((1+n) * ExpansionLabels.shifted (D (1+n))) := by ring
        _ = _ := by rw [ps]; ring
    · obtain ⟨d,hd,hd2,hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self hn (show 1 < d by omega)
      have hnq : 0 < n/d := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at he; omega
      exact he ▸ mulP (by omega : d ≠ 0) hnq.ne' (ih d hdn (by omega)) (ih _ hq hnq)
