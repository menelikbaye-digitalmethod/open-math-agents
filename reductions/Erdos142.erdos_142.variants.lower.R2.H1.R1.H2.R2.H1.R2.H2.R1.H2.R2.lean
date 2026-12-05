import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1
import Mathlib

/-!
# Removing exceptional progression differences in triadic bands

At each scale [3^j,3^(j+1)) remove up to r common differences, chosen
independently at every scale. Even and odd bands give two lacunary
sequences per choice. A nested interval construction two-colors each
sequence so that it has no monochromatic triple. Cubic averaging over the
combined colors costs 16^r, independently of the number of scales.
The remaining hypothesis is a bound for the counts after these deletions.
-/


namespace LacunaryStep142

/-- A closed interval of phases survives at each new scale. -/
theorem intervals (d : ℕ → ℕ) (n : ℕ) (hd : 0 < d 0)
    (hg : ∀ i < n, 3*d i ≤ d (i+1)) :
    ∃ l : ℚ, 0 < d n ∧ ∀ t : ℚ, l ≤ t → t ≤ l + 2 / d n →
      ∀ i ≤ n, ∃ j : ℤ, 4*(j:ℚ)+1 ≤ t*d i ∧ t*d i ≤ 4*(j:ℚ)+3 := by
  induction n with
  | zero =>
    have hp : 0 < (d 0 : ℚ) := by exact_mod_cast hd
    refine ⟨1 / d 0, hd, ?_⟩
    intro t ht hu i hi
    have := Nat.eq_zero_of_le_zero hi
    subst i
    refine ⟨0, ?_, ?_⟩
    · simpa using (div_le_iff₀ hp).mp ht
    · have he : (1 : ℚ)/d 0 + 2/d 0 = 3/d 0 := by ring
      rw [he] at hu
      simpa using (le_div_iff₀ hp).mp hu
  | succ n ih =>
    obtain ⟨l, hp, hprev⟩ := ih (fun i hi => hg i (by omega))
    have hstep := hg n (by omega)
    have hn : 0 < d (n+1) := by omega
    let e : ℚ := d (n+1)
    have he : 0 < e := by dsimp [e]; exact_mod_cast hn
    have hp' : 0 < (d n : ℚ) := by exact_mod_cast hp
    have hratio : 3 * (d n : ℚ) ≤ e := by dsimp [e]; exact_mod_cast hstep
    let j : ℤ := ⌈(l*e-1)/4⌉
    let b : ℚ := (4*(j:ℚ)+1)/e
    have cj : (l*e-1)/4 ≤ (j:ℚ) := Int.le_ceil _
    have dj : (j:ℚ) < (l*e-1)/4 + 1 := Int.ceil_lt_add_one _
    have hlow : l ≤ b := (le_div_iff₀ he).2 (by linarith)
    have hup : b ≤ l + 4/e := by
      dsimp [b]
      rw [div_le_iff₀ he, add_mul, div_mul_cancel₀ _ he.ne']
      linarith
    have hlen : (6:ℚ)/e ≤ 2/d n := (div_le_div_iff₀ he hp').2 (by linarith)
    refine ⟨b, hn, ?_⟩
    intro t ht hu i hi
    change t ≤ b + 2/e at hu
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · refine ⟨j, (div_le_iff₀ he).1 ht, ?_⟩
      have h := (mul_le_mul_of_nonneg_right hu he.le)
      norm_num [add_mul, b, div_mul_cancel₀ _ he.ne', add_assoc] at h
      exact h
    · have hsum : (4:ℚ)/e + 2/e = 6/e := by ring
      exact hprev t (hlow.trans ht) (by linarith) i (by omega)

/-- Integer bounds for the displacement also bound the difference of the floors. -/
theorem floor_gap {x y : ℚ} {a b : ℤ}
    (hl : (a:ℚ) ≤ y-x) (hu : y-x ≤ (b:ℚ)) :
    a ≤ ⌊y⌋-⌊x⌋ ∧ ⌊y⌋-⌊x⌋ ≤ b := by
  have h := Int.floor_mono (show x+(a:ℚ) ≤ y by linarith)
  have h' := Int.floor_mono (show y ≤ x+(b:ℚ) by linarith)
  rw [Int.floor_add_intCast] at h h'
  omega

/-- A rotation by a quarter to three quarters of a turn prevents three
consecutive orbit points from lying in halves with the same color. -/
theorem separating (t : ℚ) :
    ∃ c : ℕ → Fin 2, ∀ x d : ℕ, (∃ j : ℤ,
      4*(j:ℚ)+1 ≤ t*d ∧ t*d ≤ 4*(j:ℚ)+3) →
      c x = c (x+d) → c (x+d) ≠ c (x+2*d) := by
  let v (x : ℕ) : ℚ := t*x/2
  let c (x : ℕ) : Fin 2 := ⟨(⌊v x⌋ % 2).toNat, by omega⟩
  refine ⟨c, ?_⟩
  intro x d h hxy hyz
  obtain ⟨j, hj, hj'⟩ := h
  have h₁ := congrArg Fin.val hxy
  have h₂ := congrArg Fin.val hyz
  change (⌊v x⌋ % 2).toNat = (⌊v (x+d)⌋ % 2).toNat at h₁
  change (⌊v (x+d)⌋ % 2).toNat = (⌊v (x+2*d)⌋ % 2).toNat at h₂
  have hxy' : v (x+d)-v x = t*d/2 := by simp [v]; ring
  have hyz' : v (x+2*d)-v (x+d) = t*d/2 := by simp [v]; ring
  have hxz' : v (x+2*d)-v x = t*d := by linarith
  have hlong := floor_gap (x := v x) (y := v (x+2*d)) (a := 4*j+1) (b := 4*j+3)
    (by rw [hxz']; exact_mod_cast hj) (by rw [hxz']; exact_mod_cast hj')
  rcases le_total (t*d/2) (2*(j:ℚ)+1) with h | h
  · have bounds : ((2*j:ℤ):ℚ) ≤ t*d/2 ∧ t*d/2 ≤ ((2*j+1:ℤ):ℚ) := by
      push_cast; constructor <;> linarith
    have p := floor_gap (hxy' ▸ bounds.1) (hxy' ▸ bounds.2)
    have q := floor_gap (hyz' ▸ bounds.1) (hyz' ▸ bounds.2)
    omega
  · have bounds : ((2*j+1:ℤ):ℚ) ≤ t*d/2 ∧ t*d/2 ≤ ((2*j+2:ℤ):ℚ) := by
      push_cast; constructor <;> linarith
    have p := floor_gap (hxy' ▸ bounds.1) (hxy' ▸ bounds.2)
    have q := floor_gap (hyz' ▸ bounds.1) (hyz' ▸ bounds.2)
    omega

end LacunaryStep142

namespace LacunaryStep142
open Finset

theorem cube_mean {ι : Type*} [Fintype ι] (u : ι → ℕ) :
    (∑ i, u i)^3 ≤ (Fintype.card ι)^2 * ∑ i, (u i)^3 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (univ : Finset ι)
    (f := fun i => (u i : ℝ)) (p := (3:ℝ)) (by norm_num) (fun _ _ => by positivity)
  norm_num [Real.rpow_natCast] at h
  exact_mod_cast h

/-- Pick a nonempty color class satisfying the cubic budget. The price is
the square of the number of colors. -/
theorem choose_class {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ℕ)
    (a b : ℕ) (hp : ∃ i, 0 < u i)
    (h : a*(Fintype.card ι)^2*(∑ i, v i) ≤ b*(∑ i, u i)^3) :
    ∃ i, 0 < u i ∧ a*v i ≤ b*(u i)^3 := by
  classical
  by_contra! hf
  have hw (i : ι) : b*(u i)^3 ≤ a*v i := by
    by_cases hu : u i = 0
    · simp [hu]
    · exact (hf i (Nat.pos_of_ne_zero hu)).le
  obtain ⟨i,hi⟩ := hp
  have hs := sum_lt_sum (fun j (_ : j ∈ (univ : Finset ι)) => hw j)
    ⟨i, mem_univ i, hf i hi⟩
  simp only [← mul_sum] at hs
  have hq : 0 < (Fintype.card ι)^2 := pow_pos Fintype.card_pos _
  have hm := Nat.mul_lt_mul_of_pos_left hs hq
  have hn := Nat.mul_le_mul_left b (cube_mean u)
  rw [mul_left_comm b] at hn
  rw [mul_assoc a, mul_left_comm a] at h
  omega

end LacunaryStep142

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2

open Finset

/-- Two colors suffice for any finite sequence of positive differences growing
by factors of at least three. -/
def H1 : Prop := ∀ (s : ℕ → ℕ) (n : ℕ), 0 < s 0 →
    (∀ i < n, 3*s i ≤ s (i+1)) →
    ∃ c : ℕ → Fin 2, ∀ x i : ℕ, i ≤ n →
      c x = c (x+s i) → c (x+s i) ≠ c (x+2*s i)

/-- In each triadic band one can discard r exceptional common differences.
Only the count at the remaining differences enters the estimate. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      ∃ d : Fin r → ℕ → ℕ, (∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1)) ∧
        A.card^3 * 9^k * 16^r * (B.card + ((B ×ˢ Icc 1 N).filter
          (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2 ∧
            ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card) ≤ L*N*B.card^3

theorem two_colors : H1 := by
  intro s n hs hg
  obtain ⟨l, hp, hl⟩ := LacunaryStep142.intervals s n hs hg
  obtain ⟨c,hc⟩ := LacunaryStep142.separating l
  refine ⟨c, fun x i hi => hc x (s i) (hl l le_rfl ?_ i hi)⟩
  have : (0:ℚ) ≤ 2 / s n := by positivity
  linarith

/-- Alternating band indices split each row of exceptions into two lacunary
sequences. All their colors can be recorded at once. -/
theorem band_colors (h : H1) (N r : ℕ) (d : Fin r → ℕ → ℕ)
    (hd : ∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1)) :
    ∃ c : ℕ → (Fin r × Fin 2 → Fin 2), ∀ x t : ℕ, t ≤ N →
      c x = c (x+t) → c (x+t) = c (x+2*t) →
      ∀ u, t ≠ d u (Nat.log 3 t) := by
  let s (p : Fin r × Fin 2) (j : ℕ) := d p.1 (2*j+p.2.val)
  have hp (p) : 0 < s p 0 := (pow_pos (by decide : 0 < 3) _).trans_le (hd _ _).1
  have hg (p) (j : ℕ) : 3*s p j ≤ s p (j+1) := by
    let i := 2*j+p.2.val
    have hj : 2*(j+1)+p.2.val = (i+1)+1 := by dsimp [i]; omega
    change 3*d p.1 i ≤ d p.1 (2*(j+1)+p.2.val)
    rw [hj]
    calc
      _ ≤ 3*3^(i+1) := Nat.mul_le_mul_left _ (hd _ _).2.le
      _ = 3^((i+1)+1) := by rw [pow_succ]; omega
      _ ≤ _ := (hd _ _).1
  choose col hcol using fun p => h (s p) N (hp p) (fun j _ => hg p j)
  refine ⟨fun x p => col p x, ?_⟩
  intro x t ht hxy hyz u he
  let i := Nat.log 3 t
  let p : Fin r × Fin 2 := (u, ⟨i%2, by omega⟩)
  have hs : s p (i/2) = t := by
    change d u (2*(i/2) + i%2) = t
    rw [show 2*(i/2)+i%2=i by omega]
    exact he.symm
  have hj : i/2 ≤ N := (Nat.div_le_self _ _).trans ((Nat.log_le_self 3 t).trans ht)
  have hex := hcol p x (i/2) hj
  rw [hs] at hex
  exact hex (congrFun hxy p) (congrFun hyz p)

/-- A count after deletion of the exceptional differences gives a genuine
modular witness on one color class. -/
theorem remove_exceptions (h : H1) (N m r a b : ℕ) (B : Finset ℕ) (hB : B.Nonempty)
    (d : Fin r → ℕ → ℕ) (hd : ∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1))
    (hbud : a * 16^r * (B.card + ((B ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2 ∧
        ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card) ≤ b*B.card^3) :
    ∃ C ⊆ B, C.Nonempty ∧ a*(C.card + ((C ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2∈C ∧ p.1+2*p.2∈C ∧ m ∣ p.2)).card) ≤ b*C.card^3 := by
  classical
  obtain ⟨c,hc⟩ := band_colors h N r d hd
  let K := Fin r × Fin 2 → Fin 2
  let C (i : K) := B.filter (fun x => c x = i)
  let E := (B ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2 ∧
    ∀ u, p.2 ≠ d u (Nat.log 3 p.2))
  let F (i : K) := E.filter (fun p => c p.1 = i)
  have hsize : ∑ i, (C i).card = B.card := by
    simpa [C] using sum_card_fiberwise_eq_card_filter B (univ : Finset K) c
  have hcount : ∑ i, (F i).card = E.card := by
    simpa [F] using sum_card_fiberwise_eq_card_filter E (univ : Finset K) (fun p => c p.1)
  have hK : (Fintype.card K)^2 = 16^r := by
    simp [K, Fintype.card_prod]
    ring_nf
    rw [Nat.mul_comm r 4, pow_mul]
    rfl
  obtain ⟨x,hx⟩ := hB
  have hpos : 0 < (C (c x)).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨i,hi,hcost⟩ := LacunaryStep142.choose_class (fun i => (C i).card)
    (fun i => (C i).card+(F i).card) a b ⟨c x, hpos⟩ (by
      rw [sum_add_distrib, hsize, hcount, hK]
      exact hbud)
  refine ⟨C i, filter_subset _ _, card_pos.mp hi, ?_⟩
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left _ _)) hcost
  apply card_le_card
  intro p hp
  obtain ⟨hp,hy,hz,hm⟩ := mem_filter.mp hp
  obtain ⟨hx,ht⟩ := mem_product.mp hp
  obtain ⟨hx,hcx⟩ := mem_filter.mp hx
  obtain ⟨hy,hcy⟩ := mem_filter.mp hy
  obtain ⟨hz,hcz⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,ht⟩,hy,hz,hm,
    hc _ _ (mem_Icc.mp ht).2 (hcx.trans hcy.symm) (hcy.trans hcz.symm)⟩, hcx⟩

/-- In particular, if the unlisted differences support at most N triples,
one obtains an unconditional witness with m=1 and k=0. -/
theorem sparse_tail (N r : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (ha : A.Nonempty)
    (d : Fin r → ℕ → ℕ) (hd : ∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1))
    (ht : ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A ∧
        ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card ≤ N) :
    ∃ C ⊆ A, C.Nonempty ∧ A.card^3*(C.card + ((C ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2∈C ∧ p.1+2*p.2∈C)).card) ≤ (2*16^r)*N*C.card^3 := by
  have hsize : A.card ≤ N := by simpa using card_le_card hA
  have h := remove_exceptions two_colors N 1 r (A.card^3) ((2*16^r)*N) A ha d hd (by
    simp only [one_dvd, true_and]
    calc
      _ ≤ A.card^3 * 16^r * (N+N) := Nat.mul_le_mul_left _ (Nat.add_le_add hsize ht)
      _ = _ := by ring)
  simpa using h

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1.H2 := by
  rintro h ⟨L,hL⟩
  refine ⟨L, ?_⟩
  intro N A hN hA hf hi ht hs
  obtain ⟨B,hBA,hB,m,k,r,hm,hk,d,hd,hbud⟩ := hL N A hN hA hf hi ht hs
  obtain ⟨C,hCB,hC,hcost⟩ := remove_exceptions h N m r (A.card^3*9^k) (L*N) B hB d hd hbud
  exact ⟨C, fun _ hx => hBA (hCB hx), hC, m, k, hm, hk, hcost⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2
