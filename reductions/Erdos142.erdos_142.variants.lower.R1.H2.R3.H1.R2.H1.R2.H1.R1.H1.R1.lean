import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1

/-!
Every cyclic subset has an exact radix model. A rank-t encoding with base B
partitions the circle into B intervals at each of t successive frequencies.
It uses at most t*B changes across the unscaled profiles and distinguishes all
positions once p ≤ B^t. The remaining case has no radix model fitting both
budgets.
-/

-- uses note #299005 · @Katsurado, radix coordinates and cyclic variation bound
-- uses note #299678 · @Katsurado, quantitative rank and variation tradeoff

open Finset Real

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R1

/-- One color occupies at least the average number of elements. -/
def H1 : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ), (∀ x, g x < q) →
    ∃ r < q, p ≤ q*(univ.filter (fun u : ZMod p => g u = r)).card

def H2 : Prop :=
  ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
  ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ),
    (∀ x, g x < q) →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a+(i : ZMod p)*d) = g a) →
    (¬ ∃ t B : ℕ, 0 < B ∧ p ≤ B^t ∧
      (t : ℝ)+1 ≤ K*(2+log (q : ℝ))^D ∧
      log ((12*q*(t*B+1) : ℕ) : ℝ) ≤ K*(2+log (q : ℝ))^D) →
    ∃ s m : ℕ, ∃ (ξ : Fin m → ZMod p) (f : Fin m → ZMod p → ℕ) (F : (Fin m → ℕ) → ℕ),
      let A := univ.filter (fun x => g x = s)
      let V := ∑ i, hammingDist (f i) (fun x => f i (x+1))
      p ≤ q*A.card ∧
      12*q*hammingDist (fun x : ZMod p => if x ∈ A then 1 else 0)
        (fun x => F (fun i => f i (ξ i*x))) ≤ p ∧
      (m : ℝ)+1 ≤ K*(2+log (q : ℝ))^D ∧
      log ((12*q*(V+1) : ℕ) : ℝ) ≤ K*(2+log (q : ℝ))^D

theorem coarse_variation {p B : ℕ} [NeZero p] (hB : 0 < B) :
    hammingDist (fun x : ZMod p => B * x.val / p)
      (fun x => B * (x+1).val / p) ≤ B := by
  classical
  let f : ZMod p → ℕ := fun x => B * x.val / p
  let T := (univ : Finset (ZMod p)).filter (fun x => f x ≠ f (x+1))
  change T.card ≤ B
  rw [← card_range B]
  have hval : ∀ x : ZMod p, f x < B := by
    intro x
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm p B]
    exact Nat.mul_lt_mul_of_pos_left x.val_lt hB
  have hmono : ∀ {x y : ZMod p}, x.val ≤ y.val → f x ≤ f y :=
    fun h => Nat.div_le_div_right (Nat.mul_le_mul_left B h)
  have hordered : ∀ {x y : ZMod p}, x ∈ T → x.val < y.val → f x < f y := by
    intro x y hx hxy
    have hp : 1 < p := by have := y.val_lt; omega
    have hnext : (x+1).val = x.val+1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp]
      apply Nat.mod_eq_of_lt
      have := y.val_lt
      omega
    have hstep : f x ≤ f (x+1) := hmono (by omega)
    have hne : f x ≠ f (x+1) := (mem_filter.mp hx).2
    exact (lt_of_le_of_ne hstep hne).trans_le (hmono (by omega))
  refine card_le_card_of_injOn f (fun x _ => mem_range.mpr (hval x)) ?_
  intro x hx y hy heq
  apply ZMod.val_injective p
  rcases lt_trichotomy x.val y.val with h | h | h
  · exact False.elim ((hordered hx h).ne heq)
  · exact h
  · exact False.elim ((hordered hy h).ne heq.symm)

theorem radix_recurrence {p B : ℕ} [NeZero p] (i : ℕ) (x : ZMod p) :
    B^(i+1) * x.val / p =
      B * (B^i * x.val/p) + B * (((B : ZMod p)^i*x).val) / p := by
  have hp : 0 < p := NeZero.pos p
  let w := B^i*x.val
  have hcast : ((B : ZMod p)^i*x).val = w % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ← Nat.cast_mul]
    exact ZMod.val_natCast p _
  rw [hcast]
  have heq : B^(i+1) * x.val = B*(w % p) + (B*(w/p))*p := calc
    _ = B*w := by dsimp [w]; rw [pow_succ]; ring
    _ = B*(w % p + p*(w/p)) := by rw [Nat.mod_add_div]
    _ = _ := by ring
  rw [heq, Nat.add_mul_div_right _ _ hp]
  exact Nat.add_comm _ _

theorem radix_injective {p B t : ℕ} [NeZero p] (hcap : p ≤ B^t) :
    Function.Injective (fun (x : ZMod p) (i : Fin t) =>
      B * (((B : ZMod p)^i.val*x).val) / p) := by
  intro x y h
  have hdigit (i : ℕ) (hi : i < t) :
      B * (((B : ZMod p)^i*x).val) / p = B * (((B : ZMod p)^i*y).val) / p :=
    congrFun h ⟨i,hi⟩
  have hp : 0 < p := NeZero.pos p
  have hpref (i : ℕ) (hi : i ≤ t) : B^i*x.val/p = B^i*y.val/p := by
    induction i with
    | zero =>
      simp [Nat.div_eq_of_lt x.val_lt, Nat.div_eq_of_lt y.val_lt]
    | succ i ih =>
      rw [radix_recurrence i x, radix_recurrence i y,
        ih (by omega), hdigit i (by omega)]
  have hquot := hpref t le_rfl
  have hstrict {a b : ℕ} (hab : a < b) : B^t*a/p < B^t*b/p := by
    have hmul : B^t*a+p ≤ B^t*b := calc
      _ ≤ B^t*a+B^t := Nat.add_le_add_left hcap _
      _ = B^t*(a+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hstep := Nat.div_le_div_right (c := p) hmul
    rw [show B^t*a+p = B^t*a+1*p by simp, Nat.add_mul_div_right _ _ hp] at hstep
    omega
  apply ZMod.val_injective p
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · exact False.elim ((hstrict hlt).ne hquot)
  · exact heq
  · exact False.elim ((hstrict hgt).ne hquot.symm)

theorem radix_model {p B t : ℕ} [NeZero p] (hB : 0 < B) (hcap : p ≤ B^t)
    (A : Finset (ZMod p)) :
    ∃ (ξ : Fin t → ZMod p) (f : Fin t → ZMod p → ℕ) (F : (Fin t → ℕ) → ℕ),
      hammingDist (fun x : ZMod p => if x ∈ A then 1 else 0)
        (fun x => F (fun i => f i (ξ i*x))) = 0 ∧
      (∑ i, hammingDist (f i) (fun x => f i (x+1))) ≤ t*B := by
  classical
  let ξ : Fin t → ZMod p := fun i => (B : ZMod p)^i.val
  let f : Fin t → ZMod p → ℕ := fun _ x => B*x.val/p
  let encode : ZMod p → Fin t → ℕ := fun x i => f i (ξ i*x)
  have henc : Function.Injective encode := radix_injective hcap
  let F : (Fin t → ℕ) → ℕ := fun d => if ∃ y ∈ A, encode y = d then 1 else 0
  refine ⟨ξ,f,F,hammingDist_eq_zero.mpr ?_,?_⟩
  · funext x
    have hmem : (∃ y ∈ A, encode y = encode x) ↔ x ∈ A := by
      constructor
      · rintro ⟨y,hy,heq⟩
        simpa [henc heq] using hy
      · intro hx
        exact ⟨x,hx,rfl⟩
    change (if x ∈ A then 1 else 0) =
      (if ∃ y ∈ A, encode y = encode x then 1 else 0)
    simp only [hmem]
  · calc
      _ ≤ ∑ _i : Fin t, B := sum_le_sum (fun _ _ => coarse_variation hB)
      _ = t*B := by simp

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1.H1 := by
  classical
  rintro largeClass ⟨K, D, hK, hD, model⟩
  refine ⟨K, D, hK, hD, ?_⟩
  intro p q hp g hg hfree
  by_cases h : ∃ t B : ℕ, 0 < B ∧ p ≤ B^t ∧
      (t : ℝ)+1 ≤ K*(2+log (q : ℝ))^D ∧
      log ((12*q*(t*B+1) : ℕ) : ℝ) ≤ K*(2+log (q : ℝ))^D
  · obtain ⟨t,B,hB,hcap,hrank,hbudget⟩ := h
    obtain ⟨r,_,hdense⟩ := largeClass p q g hg
    let A := univ.filter (fun x : ZMod p => g x = r)
    obtain ⟨ξ, f, F, herr, hvar⟩ := radix_model hB hcap A
    let V := ∑ i, hammingDist (f i) (fun x => f i (x+1))
    refine ⟨r,t,ξ,f,F,hdense,?_,hrank,?_⟩
    · change 12*q*hammingDist (fun x : ZMod p => if x ∈ A then 1 else 0)
        (fun x => F (fun i => f i (ξ i*x))) ≤ p
      simp [herr]
    · change log ((12*q*(V+1) : ℕ) : ℝ) ≤ _
      have hq : 0 < q := (Nat.zero_le _).trans_lt (hg 0)
      have hpos : 0 < 12*q*(V+1) := by positivity
      have hle : 12*q*(V+1) ≤ 12*q*(t*B+1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ hvar)
      exact (log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)).trans hbudget
  · exact model p q g hg hfree h

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R1
