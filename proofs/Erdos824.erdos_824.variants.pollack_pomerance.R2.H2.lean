import OMAReductions.R_Erdos824_erdos_824_variants_pollack_pomerance_R2
import Mathlib


/-!
The integer bound for coprime pairs with equal divisor sums.

Section 6 of Pollack and Pomerance, Some problems of Erdős on the sum-of-divisors
function, Trans. Amer. Math. Soc. Ser. B 3 (2016), doi:10.1090/btran/10,
uses products of distinct primes. Here we upper bound the number of successor
products by weighting their prime factors. A truncated upper sieve supplies the
primes with enough weight. Cauchy–Schwarz bounds the loss from removing repeated
entries before mapping the ordered tuples to the pairs counted by Erdos824.h.
-/

open Finset
open scoped BigOperators

namespace Pollack824

section Match

variable {A B C D G : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq G]

def collisions (u : A → G) (v : B → G) : Finset (A × B) :=
  univ.filter fun p => u p.1 = v p.2

theorem card_matches_congr (e : A × B ≃ C × D) {u : A → G} {v : B → G}
    {u' : C → G} {v' : D → G}
    (h : ∀ p, u p.1 = v p.2 ↔ u' (e p).1 = v' (e p).2) :
    (collisions u v).card = (collisions u' v').card := by
  classical
  have he : (collisions u v).map e.toEmbedding = collisions u' v' := by
    ext p
    obtain ⟨p, rfl⟩ := e.surjective p
    simp [collisions, h]
  rw [← he, card_map]

theorem can_match (u : A → G) (v : B → G) (p : A × B) :
    p ∈ collisions u v ↔ u p.1 = v p.2 := by simp [collisions]

theorem card_matches (u : A → G) (v : B → G) (S : Finset G)
    (hu : ∀ a, u a ∈ S) :
    (collisions u v).card =
      ∑ g ∈ S, (univ.filter fun a => u a = g).card *
        (univ.filter fun b => v b = g).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : A × B => u p.1) (t := S) (fun p _ => hu p.1)]
  apply Finset.sum_congr rfl
  intro g hg
  rw [← Finset.card_product]
  congr 1
  ext p
  simp [collisions, and_comm]
  exact fun h => ⟨fun hh => hh.symm.trans h, fun hh => h.trans hh.symm⟩

theorem matches_cauchy (u : A → G) (v : B → G) :
    (collisions u v).card ^ 2 ≤ (collisions u u).card * (collisions v v).card := by
  classical
  let S := univ.image u ∪ univ.image v
  have hu (a : A) : u a ∈ S := by simp [S]
  have hv (b : B) : v b ∈ S := by simp [S]
  rw [card_matches u v S hu, card_matches u u S hu, card_matches v v S hv]
  simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq S
    (fun g => (univ.filter fun a => u a = g).card)
    (fun g => (univ.filter fun b => v b = g).card)

theorem matches_lower (u : A → G) :
    Fintype.card A ^ 2 ≤ (univ.image u).card * (collisions u u).card := by
  classical
  let S := univ.image u
  let f (g : G) := (univ.filter fun a => u a = g).card
  have hu (a : A) : u a ∈ S := by simp [S]
  have hs : Fintype.card A = ∑ g ∈ S, f g :=
    Finset.card_eq_sum_card_fiberwise (s := univ) (f := u) (fun a _ => hu a)
  rw [show univ.image u = S from rfl, card_matches u u S hu, hs]
  simpa [f, pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) f

end Match

section Energy

variable {A G : Type*} [Fintype A] [CommGroup G] [DecidableEq G]

def tupleProd (w : A → G) {k : ℕ} (f : Fin k → A) : G := ∏ i, w (f i)

omit [Fintype A] [DecidableEq G] in
theorem tupleProd_cons (w : A → G) {k : ℕ} (a : A) (f : Fin k → A) :
    tupleProd w (Fin.cons a f) = w a * tupleProd w f := by
  simp [tupleProd, Fin.prod_univ_succ]

def energy (w : A → G) (k : ℕ) : ℕ :=
  (collisions (tupleProd w (k := k)) (tupleProd w (k := k))).card

theorem energy_zero (w : A → G) : energy w 0 = 1 := by
  simp [energy, collisions, tupleProd]

theorem energy_pos [Nonempty A] (w : A → G) (k : ℕ) : 0 < energy w k := by
  let f : Fin k → A := fun _ => Classical.arbitrary A
  exact card_pos.mpr ⟨(f,f), (can_match _ _ _).mpr rfl⟩

theorem energy_lower (w : A → G) (k : ℕ) :
    (Fintype.card A)^(2*k) ≤
      (univ.image (tupleProd w (k := k))).card * energy w k := by
  simpa [energy, Fintype.card_fun, ← pow_mul, Nat.mul_comm 2] using
    matches_lower (tupleProd w (k := k))

def signedTuple (w : A → G) {k : ℕ} (z : A × (Fin k → A)) : G :=
  tupleProd w z.2 / w z.1

theorem energy_signed (w : A → G) (k : ℕ) :
    (collisions (signedTuple w (k := k)) (signedTuple w (k := k))).card =
      energy w (k+1) := by
  let e : (A × (Fin k → A)) × (A × (Fin k → A)) ≃
      (Fin (k+1) → A) × (Fin (k+1) → A) :=
    { toFun := fun z => (Fin.cons z.2.1 z.1.2, Fin.cons z.1.1 z.2.2)
      invFun := fun z => ((z.2 0, Fin.tail z.1), (z.1 0, Fin.tail z.2))
      left_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; simp
      right_inv := by rintro ⟨_,_⟩; simp }
  apply card_matches_congr e
  rintro ⟨⟨a, f⟩,⟨b, g⟩⟩
  change _ ↔ tupleProd w (Fin.cons b f) = tupleProd w (Fin.cons a g)
  simpa [signedTuple, tupleProd_cons, mul_comm] using
    (div_eq_div_iff_mul_eq_mul (a := tupleProd w f) (b := w a)
      (c := tupleProd w g) (d := w b))

theorem energy_convex (w : A → G) (k : ℕ) :
    energy w (k+1)^2 ≤ energy w k * energy w (k+2) := by
  let e : (Fin (k+1) → A) × (Fin (k+1) → A) ≃
      (Fin k → A) × (A × (Fin (k+1) → A)) :=
    { toFun := fun z => (Fin.tail z.1, z.1 0, z.2)
      invFun := fun z => (Fin.cons z.2.1 z.1, z.2.2)
      left_inv := by rintro ⟨_,_⟩; simp
      right_inv := by rintro ⟨_,_,_⟩; simp }
  have h : energy w (k+1) =
      (collisions (tupleProd w (k := k)) (signedTuple w (k := k+1))).card := by
    apply card_matches_congr e
    rintro ⟨f, g⟩
    change tupleProd w f = tupleProd w g ↔
      tupleProd w (Fin.tail f) = tupleProd w g / w (f 0)
    rw [eq_div_iff_mul_eq', mul_comm, ← tupleProd_cons, Fin.cons_self_tail]
  rw [h]
  have hc := matches_cauchy (tupleProd w (k := k)) (signedTuple w (k := k+1))
  rw [energy_signed] at hc
  exact hc

end Energy

end Pollack824

namespace Pollack824

/-- A lower exponential bound on a log convex sequence also controls all earlier terms. -/
theorem convex_scale (E : ℕ → ℕ) (hzero : E 0 = 1) (hpos : ∀ k, 0 < E k)
    (hstep : ∀ k, E (k+1)^2 ≤ E k * E (k+2))
    {B : ℝ} (hB : 0 < B) {j k : ℕ} (hjk : j ≤ k) (hK : 0 < k)
    (hlo : B^k ≤ (E k : ℝ)) : B^(k-j) * (E j : ℝ) ≤ E k := by
  let L (i : ℕ) := Real.log (E i : ℝ)
  have hp (i : ℕ) : 0 < (E i : ℝ) := by exact_mod_cast hpos i
  have hL0 : L 0 = 0 := by simp [L, hzero]
  have hconv (i : ℕ) : 2*L (i+1) ≤ L i + L (i+2) := by
    have hh : ((E (i+1) : ℝ)^2) ≤ (E i : ℝ) * (E (i+2) : ℝ) := by exact_mod_cast hstep i
    have h := Real.log_le_log (pow_pos (hp _) _) hh
    simpa [L, Real.log_pow, Real.log_mul (hp _).ne' (hp (i+2)).ne'] using h
  have havg (i : ℕ) : ((i : ℝ) + 1) * L i ≤ (i : ℝ) * L (i+1) := by
    induction i with
    | zero => simp [hL0]
    | succ i ih =>
      have hc := mul_le_mul_of_nonneg_left (hconv i) (show 0 ≤ (i : ℝ)+1 by positivity)
      push_cast
      nlinarith only [ih, hc]
  have hmono : Monotone (fun i : ℕ => L (i+1) / ((i : ℝ)+1)) := by
    apply monotone_nat_of_le_succ
    intro i
    have hh := havg (i+1)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast at hh ⊢
    simpa [mul_comm] using hh
  have hx : (k : ℝ) * L j ≤ (j : ℝ) * L k := by
    cases j with
    | zero => simp [hL0]
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        have hh := hmono (show j ≤ k by omega)
        have he := (div_le_div_iff₀ (by positivity) (by positivity)).mp hh
        simpa [mul_comm, Nat.cast_succ] using he
  have hlog := Real.log_le_log (pow_pos hB k) hlo
  rw [Real.log_pow] at hlog
  have hdiff : ((k-j : ℕ) : ℝ) = (k : ℝ)-(j : ℝ) := Nat.cast_sub hjk
  have hl := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((k-j : ℕ) : ℝ) by positivity)
  have hkk : (0 : ℝ) < k := by exact_mod_cast hK
  apply (Real.log_le_log_iff (mul_pos (pow_pos hB _) (hp _)) (hp _)).mp
  rw [Real.log_mul (pow_pos hB _).ne' (hp _).ne', Real.log_pow]
  have hmul : (k : ℝ) * ((((k-j : ℕ) : ℝ) * Real.log B) + L j) ≤ (k : ℝ)*L k := by
    rw [hdiff] at hl ⊢
    change (k : ℝ)*Real.log B ≤ L k at hlog
    change ((k : ℝ)-(j : ℝ))*((k : ℝ)*Real.log B) ≤ ((k : ℝ)-(j : ℝ))*L k at hl
    nlinarith only [hx, hl]
  exact le_of_mul_le_mul_left hmul hkk

end Pollack824


/- Bounds on collisions with a specified repeated entry. -/

open Finset
open scoped BigOperators

namespace Pollack824

section Repeats

variable {A G : Type*} [Fintype A] [DecidableEq A] [CommGroup G] [DecidableEq G]

omit [Fintype A] [DecidableEq A] [DecidableEq G] in
theorem tupleProd_remove (w : A → G) {k : ℕ} (f : Fin (k+1) → A) (i : Fin (k+1)) :
    tupleProd w f = w (f i) * tupleProd w (i.removeNth f) :=
  Fin.prod_univ_succAbove (fun j => w (f j)) i

theorem shared_count (w : A → G) (k : ℕ) (i j : Fin (k+1)) :
    ((collisions (tupleProd w) (tupleProd w)).filter
      (fun z => z.1 i = z.2 j)).card ≤ Fintype.card A * energy w k := by
  classical
  change _ ≤ (univ : Finset A).card * (collisions (tupleProd w (k := k)) (tupleProd w)).card
  rw [← card_product]
  apply card_le_card_of_injOn
    (fun z : (Fin (k+1) → A) × (Fin (k+1) → A) =>
      (z.1 i, i.removeNth z.1, j.removeNth z.2))
  · rintro ⟨f,g⟩ hz
    obtain ⟨hp, hfg⟩ := mem_filter.mp hz
    have h0 := (can_match _ _ _).mp hp
    change tupleProd w f = tupleProd w g at h0
    change f i = g j at hfg
    rw [tupleProd_remove w f i, tupleProd_remove w g j, hfg] at h0
    exact mem_product.mpr ⟨mem_univ _, (can_match _ _ _).mpr (mul_left_cancel h0)⟩
  · rintro ⟨f,g⟩ hz ⟨f',g'⟩ hz' he
    obtain ⟨h1,h2,h3⟩ := by simpa [Prod.mk.injEq] using he
    have hfg := (mem_filter.mp hz).2
    have hfg' := (mem_filter.mp hz').2
    change f i = g j at hfg
    change f' i = g' j at hfg'
    apply Prod.ext
    · exact (Fin.insertNth_self_removeNth i f).symm.trans (Fin.insertNth_eq_iff.mpr ⟨h1,h2⟩)
    · have h : g j = g' j := hfg.symm.trans (h1.trans hfg')
      exact (Fin.insertNth_self_removeNth j g).symm.trans (Fin.insertNth_eq_iff.mpr ⟨h,h3⟩)

theorem left_repeat_count (w : A → G) (k : ℕ) (i j : Fin (k+2)) (hij : i ≠ j) :
    ((collisions (tupleProd w (k := k+2)) (tupleProd w (k := k+2))).filter
      (fun z => z.1 i = z.1 j)).card ≤
        ∑ a : A, (collisions (fun f : Fin k → A => w a ^ 2 * tupleProd w f)
          (tupleProd w (k := k+2))).card := by
  classical
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  rw [← card_sigma]
  let strip (f : Fin (k+2) → A) := j'.removeNth (i.removeNth f)
  let F (z : (Fin (k+2) → A) × (Fin (k+2) → A)) :
      Σ a : A, (Fin k → A) × (Fin (k+2) → A) :=
    ⟨z.1 i, (strip z.1, z.2)⟩
  apply card_le_card_of_injOn F
  · rintro ⟨f,g⟩ hz
    obtain ⟨hp, hff⟩ := mem_filter.mp hz
    have h0 := (can_match _ _ _).mp hp
    change tupleProd w f = tupleProd w g at h0
    change f i = f j at hff
    rw [tupleProd_remove w f i, tupleProd_remove w (i.removeNth f) j',
      Fin.removeNth_apply, hj', ← hff, ← mul_assoc, ← pow_two] at h0
    exact mem_sigma.mpr ⟨mem_univ _, (can_match _ _ _).mpr h0⟩
  · rintro ⟨f,g⟩ hz ⟨f',g'⟩ hz' he
    have h1 : f i = f' i := congrArg Sigma.fst he
    have h2 : strip f = strip f' ∧ g = g' :=
      Prod.mk.inj (congrArg (fun p : Σ _ : A, (Fin k → A) × (Fin (k+2) → A) => p.2) he)
    have hf : f i = f j := (mem_filter.mp hz).2
    have hf' : f' i = f' j := (mem_filter.mp hz').2
    have hh : (i.removeNth f) j' = (i.removeNth f') j' := by
      simp only [Fin.removeNth_apply, hj']
      exact hf.symm.trans (h1.trans hf')
    have hr : i.removeNth f = i.removeNth f' :=
      (Fin.insertNth_self_removeNth j' (i.removeNth f)).symm.trans
        (Fin.insertNth_eq_iff.mpr ⟨hh,h2.1⟩)
    exact Prod.ext ((Fin.insertNth_self_removeNth i f).symm.trans
      (Fin.insertNth_eq_iff.mpr ⟨h1,hr⟩)) h2.2

theorem repeat_count_swap (w : A → G) (k : ℕ) (i j : Fin k) :
    ((collisions (tupleProd w (k := k)) (tupleProd w (k := k))).filter
      (fun z => z.2 i = z.2 j)).card =
    ((collisions (tupleProd w (k := k)) (tupleProd w (k := k))).filter
      (fun z => z.1 i = z.1 j)).card := by
  classical
  let e := Equiv.prodComm (Fin k → A) (Fin k → A)
  have he : ((collisions (tupleProd w (k := k)) (tupleProd w (k := k))).filter
      (fun z => z.2 i = z.2 j)).map e.toEmbedding =
      ((collisions (tupleProd w (k := k)) (tupleProd w (k := k))).filter (fun z => z.1 i = z.1 j)) := by
    ext z
    obtain ⟨a, rfl⟩ := e.surjective z
    simp [e, collisions, eq_comm]
  rw [← he, card_map]

noncomputable def distinctCollisions (w : A → G) (k : ℕ) :
    Finset ((Fin k → A) × (Fin k → A)) :=
  (collisions (tupleProd w) (tupleProd w)).filter fun z =>
    Function.Injective (Sum.elim z.1 z.2)

theorem distinct_lower (w : A → G) [Nonempty A] (k : ℕ) {B : ℝ} (hB : 0 < B)
    (h0 : B^(k+2) ≤ (energy w (k+2) : ℝ))
    (hB' : 8*((k : ℝ)+2)^2*Fintype.card A ≤ B) :
    (energy w (k+2):ℝ) / 2 ≤ (distinctCollisions w (k+2)).card := by
  classical
  let E := energy w
  let n := k+2
  let S := collisions (tupleProd w (k := n)) (tupleProd w (k := n))
  let I := Fin n ⊕ Fin n
  let clash (ij : I × I) : Finset ((Fin n → A) × (Fin n → A)) :=
    if ij.1 = ij.2 then ∅ else S.filter fun z => Sum.elim z.1 z.2 ij.1 = Sum.elim z.1 z.2 ij.2
  have H (j : ℕ) (hj : j ≤ n) : B^(n-j)*(E j : ℝ) ≤ E n :=
    convex_scale E (energy_zero w) (energy_pos w) (energy_convex w) hB hj (by omega) h0
  have h1 : (E (k+1):ℝ) ≤ (E n:ℝ) / B := by
    have h := H (k+1) (by omega)
    rw [show n-(k+1) = 1 by dsimp [n]; omega, pow_one, mul_comm] at h
    exact (le_div_iff₀ hB).mpr h
  have h2 : B^2*(E k:ℝ) ≤ E n := by
    simpa only [show n-k = 2 by dsimp [n]; omega] using H k (by omega)
  have hlocal (a : A) :
      ((collisions (fun f : Fin k → A => w a ^ 2 * tupleProd w f)
          (tupleProd w (k := n))).card : ℝ) ≤ (E n:ℝ)/B := by
    let f (v : Fin k → A) := w a ^ 2 * tupleProd w v
    have hf : (collisions f f).card = E k :=
      card_matches_congr (Equiv.refl _) (fun v => mul_right_inj (w a ^ 2))
    have hc := matches_cauchy f (tupleProd w (k := n))
    rw [hf] at hc
    let C := (collisions f (tupleProd w (k := n))).card
    have hh : (C : ℝ)^2 ≤ (E k : ℝ)*(E n : ℝ) := by exact_mod_cast hc
    have hm : ((C:ℝ)*B)^2 ≤ (E n : ℝ)^2 := by
      rw [mul_pow]
      calc
        _ ≤ ((E k:ℝ)*(E n:ℝ))*B^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
        _ = (B^2*(E k:ℝ))*(E n:ℝ) := by ring
        _ ≤ (E n:ℝ)*(E n:ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := (pow_two _).symm
    exact (le_div_iff₀ hB).mpr ((sq_le_sq₀ (by positivity) (by positivity)).mp hm)
  have hb (a b : Fin n) (hab : a ≠ b) :
      ((S.filter (fun z => z.1 a = z.1 b)).card : ℝ) ≤ Fintype.card A*((E n:ℝ)/B) := by
    have h := left_repeat_count w k a b hab
    have hh : ((S.filter (fun z => z.1 a = z.1 b)).card : ℝ) ≤
        ∑ p : A, ((collisions (fun f : Fin k → A => w p ^ 2 * tupleProd w f)
          (tupleProd w (k := n))).card : ℝ) := by exact_mod_cast h
    refine hh.trans ?_
    simpa using Finset.sum_le_sum (s := (univ : Finset A)) (fun p _ => hlocal p)
  have hs (a b : Fin n) :
      ((S.filter (fun z => z.1 a = z.2 b)).card : ℝ) ≤ Fintype.card A*((E n:ℝ)/B) := by
    have h := shared_count w (k+1) a b
    have hh : ((S.filter (fun z => z.1 a = z.2 b)).card : ℝ) ≤
        Fintype.card A * (E (k+1):ℝ) := by exact_mod_cast h
    exact hh.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hcl (ij : I × I) : ((clash ij).card : ℝ) ≤ Fintype.card A*((E n:ℝ)/B) := by
    rcases ij with ⟨i,j⟩
    by_cases h : i=j
    · simp only [clash, h, if_true, card_empty, Nat.cast_zero]; positivity
    simp only [clash, h, if_false]
    rcases i with (i|i) <;> rcases j with (j|j)
    · exact hb i j (fun he => h (congrArg Sum.inl he))
    · exact hs i j
    · simpa only [Sum.elim_inl, Sum.elim_inr, eq_comm] using hs j i
    · change ((S.filter fun z => z.2 i = z.2 j).card : ℝ) ≤ _
      have he := repeat_count_swap w n i j
      change (S.filter fun z => z.2 i = z.2 j).card = (S.filter fun z => z.1 i = z.1 j).card at he
      rw [he]
      exact hb i j (fun he => h (congrArg Sum.inr he))
  let Bad := S.filter fun z => ¬ Function.Injective (Sum.elim z.1 z.2)
  have hcov : Bad ⊆ (univ : Finset (I×I)).biUnion clash := by
    intro p hp
    obtain ⟨hp', hx⟩ := mem_filter.mp hp
    simp only [Function.Injective] at hx
    push Not at hx
    obtain ⟨i, j, he, hne⟩ := hx
    exact mem_biUnion.mpr ⟨(i,j), mem_univ _, by simpa [clash, hne] using
      (mem_filter.mpr ⟨hp',he⟩ : p ∈ S.filter fun z => Sum.elim z.1 z.2 i = Sum.elim z.1 z.2 j)⟩
  have hcount : (Bad.card : ℝ) ≤ (Fintype.card (I×I):ℝ)*(Fintype.card A*((E n:ℝ)/B)) := by
    have h := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hh : (Bad.card : ℝ) ≤ ∑ ij : I × I, ((clash ij).card : ℝ) := by exact_mod_cast h
    refine hh.trans ?_
    simpa using Finset.sum_le_sum (s := (univ : Finset (I×I))) (fun ij _ => hcl ij)
  have hhalf : (Bad.card : ℝ) ≤ (E n:ℝ)/2 := by
    have hcard : (Fintype.card (I×I) : ℝ) = 4*((k:ℝ)+2)^2 := by
      simp [I, n, Fintype.card_prod, Fintype.card_sum]
      ring
    rw [hcard] at hcount
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    calc
      _ ≤ (4*((k:ℝ)+2)^2*(Fintype.card A*((E n:ℝ)/B)))*2 :=
        mul_le_mul_of_nonneg_right hcount (by norm_num)
      _ = (8*((k:ℝ)+2)^2*Fintype.card A)*(E n:ℝ)/B := by ring
      _ ≤ _ := (div_le_iff₀ hB).mpr (by
        rw [mul_comm (E n : ℝ) B]
        exact mul_le_mul_of_nonneg_right hB' (show 0 ≤ (E n : ℝ) by positivity))
  have hpart : (distinctCollisions w n).card + Bad.card = E n :=
    Finset.card_filter_add_card_filter_not (s := S) _
  have hh : ((distinctCollisions w n).card:ℝ) + (Bad.card:ℝ) = E n := by exact_mod_cast hpart
  linarith

end Repeats

end Pollack824


/- Finite enumeration of prime powers with multiplicative weights. -/

open Finset Filter
open scoped BigOperators

namespace Pollack824

noncomputable def primeWeight (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  n.factorization.prod fun p e => w p ^ e

theorem primeWeight_mul (w : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeWeight w (a*b) = primeWeight w a * primeWeight w b := by
  unfold primeWeight
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]

theorem primeWeight_prod (w : ℕ → ℝ) {A : Type*} (A₀ : Finset A) (f : A → ℕ)
    (h : ∀ a ∈ A₀, f a ≠ 0) :
    primeWeight w (∏ a ∈ A₀, f a) = ∏ a ∈ A₀, primeWeight w (f a) := by
  classical
  induction A₀ using Finset.induction_on with
  | empty => simp [primeWeight]
  | insert a s ha ih =>
    have hs : ∀ a ∈ s, f a ≠ 0 := fun b hb => h b (mem_insert_of_mem hb)
    rw [prod_insert ha, prod_insert ha, primeWeight_mul w (h a (mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr hs), ih hs]

theorem primeWeight_inv (n : ℕ) (hn : n ≠ 0) :
    primeWeight (fun p => (p : ℝ)⁻¹) n = (n : ℝ)⁻¹ := by
  have he := Nat.prod_primeFactors_pow_factorization hn
  symm
  calc (n : ℝ)⁻¹ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ)⁻¹ :=
        congrArg (fun a : ℕ => (a : ℝ)⁻¹) he
    _ = _ := by simp [primeWeight, Finsupp.prod, Nat.cast_prod, Nat.cast_pow,
      Finset.prod_inv_distrib, inv_pow]

theorem primeWeight_list (w : ℕ → ℝ) (n : ℕ) :
    primeWeight w n = (n.primeFactorsList.map w).prod := by
  have he (f : ℕ →₀ ℕ) : f.prod (fun p e => w p ^ e) = (f.toMultiset.map w).prod := by
    classical
    refine f.induction ?_ ?_
    · simp
    · intro a m g ha hm ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _),
        ih, Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add]
      simp [Multiset.map_nsmul, Multiset.prod_nsmul]
  rw [primeWeight, he, Nat.factorization_eq_primeFactorsList_multiset]
  simp

theorem sum_weight_le_product (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (P S : Finset ℕ) (L : ℕ)
    (h : ∀ n ∈ S, n ≠ 0 ∧ n.primeFactors ⊆ P ∧ ∀ p ∈ P, n.factorization p ≤ L) :
    (∑ n ∈ S, primeWeight w n) ≤ ∏ p ∈ P, ∑ i : Fin (L+1), w p ^ i.val := by
  classical
  let code (n : ℕ) (p : P) : Fin (L+1) :=
    ⟨n.factorization p.val % (L+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hc (n : ℕ) (hn : n ∈ S) (p : P) : (code n p).val = n.factorization p.val :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((h n hn).2.2 p p.2))
  have inj : Set.InjOn code S := by
    intro a ha b hb hab
    apply Nat.eq_of_factorization_eq (h a ha).1 (h b hb).1
    intro p
    by_cases hp : p ∈ P
    · let pp : P := ⟨p,hp⟩
      simpa only [hc a ha, hc b hb] using congrArg Fin.val (congrFun hab pp)
    · have hpa : p ∉ a.factorization.support := fun hm => hp ((h a ha).2.1 hm)
      have hpb : p ∉ b.factorization.support := fun hm => hp ((h b hb).2.1 hm)
      rw [Finsupp.notMem_support_iff.mp hpa, Finsupp.notMem_support_iff.mp hpb]
  let g (f : P → Fin (L+1)) := ∏ p : P, w p ^ (f p).val
  have hg (n : ℕ) (hn : n ∈ S) : g (code n) = primeWeight w n := by
    dsimp only [g]
    simp_rw [hc n hn]
    rw [Finset.prod_coe_sort (s := P) (f := fun p : ℕ => w p ^ n.factorization p)]
    change (∏ p ∈ P, w p ^ n.factorization p) = ∏ p ∈ n.primeFactors, w p ^ n.factorization p
    symm
    apply Finset.prod_subset (h n hn).2.1
    intro p _ hp
    rw [Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from hp), pow_zero]
  calc
    _ = ∑ f ∈ S.image code, g f := by
      rw [Finset.sum_image inj]
      exact Finset.sum_congr rfl fun n hn => (hg n hn).symm
    _ ≤ ∑ f, g f := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro f _ _
      exact Finset.prod_nonneg fun p _ => pow_nonneg (hw _) _
    _ = _ := by
      exact (Fintype.prod_sum (fun p : P => fun i : Fin (L+1) => w p ^ i.val)).symm.trans
        (Finset.prod_coe_sort (s := P) (f := fun p : ℕ => ∑ i : Fin (L+1), w p ^ i.val))

noncomputable def weight (z q : ℕ) : ℝ :=
  if 2*z < q then (z : ℝ) / q else 1

theorem weight_nonneg (z q : ℕ) : 0 ≤ weight z q := by
  unfold weight
  split <;> positivity

def largeFactors (z : ℕ) (l : List ℕ) : List ℕ :=
  l.filter fun q => decide (2*z < q)

def smallFactorProd (z : ℕ) (l : List ℕ) : ℕ :=
  (l.filter fun q => decide (q ≤ 2*z)).prod

theorem factor_split (z : ℕ) (l : List ℕ) :
    l.prod = smallFactorProd z l * (largeFactors z l).prod := by
  induction l with
  | nil => simp [smallFactorProd, largeFactors]
  | cons q l ih =>
    by_cases h : 2*z < q
    · simp [smallFactorProd, largeFactors, h, Nat.not_le_of_lt h] at ih ⊢
      rw [ih]
      ac_rfl
    · simp [smallFactorProd, largeFactors, h, Nat.le_of_not_gt h] at ih ⊢
      rw [ih]
      ac_rfl

theorem factor_weight_formula (z : ℕ) (l : List ℕ) (h : ∀ q ∈ l, 0 < q) :
    (l.map (weight z)).prod * (l.prod : ℝ) =
      (smallFactorProd z l : ℝ) * (z : ℝ)^(largeFactors z l).length := by
  induction l with
  | nil => simp [smallFactorProd, largeFactors]
  | cons q l ih =>
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (h q (List.mem_cons_self)).ne'
    have hl : ∀ p ∈ l, 0 < p := fun p hp => h p (List.mem_cons_of_mem _ hp)
    by_cases h' : 2*z < q
    · have hl' := ih hl
      have hc : (z:ℝ) / q * q = z := div_mul_cancel₀ _ hq
      simp [weight, h', Nat.not_le_of_lt h', smallFactorProd, largeFactors, pow_succ] at hl' ⊢
      calc
        _ = ((z:ℝ) / q * q) * ((l.map (weight z)).prod * (l.map Nat.cast : List ℝ).prod) := by ring
        _ = _ := by
          rw [hc, hl']
          ring
    · have hl' := ih hl
      simp [weight, h', Nat.le_of_not_gt h', smallFactorProd, largeFactors] at hl' ⊢
      linear_combination (q : ℝ) * hl'

end Pollack824


/- Bounds on prime reciprocals and the Euler products needed in the sieve. -/

open Finset Filter Real
open scoped BigOperators

namespace Pollack824

theorem harmonic_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ := by
  simp [harmonic_eq_sum_Icc]

theorem harmonic_real_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  rw [harmonic_real]
  positivity

theorem geom_cap (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (L : ℕ) :
    (∑ i : Fin L, r^i.val) ≤ (1-r)⁻¹ := by
  induction L with
  | zero => simpa using (inv_nonneg.mpr (sub_nonneg.mpr hr'.le))
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', ← mul_sum]
    calc
      _ ≤ 1 + r*(1-r)⁻¹ := by gcongr
      _ = _ := by field_simp [ne_of_gt (sub_pos.mpr hr')]; ring

theorem primeEuler_lower (P : ℕ) :
    (harmonic P : ℝ) ≤ ∏ p ∈ P.primesLE, (1-(p:ℝ)⁻¹)⁻¹ := by
  rw [harmonic_real]
  calc
    _ = ∑ v ∈ Icc 1 P, primeWeight (fun p => (p : ℝ)⁻¹) v := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [primeWeight_inv v (Nat.ne_of_gt (mem_Icc.mp hv).1)]
    _ ≤ ∏ p ∈ P.primesLE, ∑ i : Fin (P+1), ((p:ℝ)⁻¹)^i.val := by
      apply sum_weight_le_product _ (fun p => by positivity)
      intro v hv
      obtain ⟨hv0,hvP⟩ := mem_Icc.mp hv
      refine ⟨by omega, ?_, ?_⟩
      · intro p hp
        exact Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd hv0 (Nat.dvd_of_mem_primeFactors hp)).trans hvP,
            Nat.prime_of_mem_primeFactors hp⟩
      · intro p hp
        apply Nat.factorization_le_of_le_pow
        exact hvP.trans ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primesLE hp).two_le _))
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro p _
        positivity
      · intro p hp
        have hp0 : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
        exact geom_cap _ (by positivity) ((inv_lt_one₀ (by linarith)).mpr hp0) _

theorem primeRecip_dyadic (a : ℕ) :
    (∑ p ∈ (2^(a+1) : ℕ).primesLE, (p:ℝ)⁻¹) ≤ 1 + 4*(harmonic a : ℝ) := by
  classical
  induction a with
  | zero =>
    have h : (2:ℕ).primesLE = {2} := by decide
    norm_num [h, harmonic]
  | succ a ih =>
    let n := (2:ℕ)^(a+1)
    let Q := (2*n).primesLE
    let V := n.primesLE
    have hv : V ⊆ Q := Nat.primesLE_mono (by dsimp [n]; omega)
    have hn : (0:ℝ) < n := by positivity
    have ha : (0:ℝ) < (a : ℝ)+1 := by positivity
    have ht := Real.log_pos (by norm_num : (1:ℝ)<2)
    have h1 : (∑ p ∈ Q \ V, (p:ℝ)⁻¹) ≤ 4 / ((a:ℝ)+1) := by
      have hsum : (∑ p ∈ Q \ V, log (p:ℝ)) ≤ log 4 * (2*(n:ℝ)) := by
        have hh : (∑ p ∈ Q \ V, log (p:ℝ)) ≤ ∑ p ∈ Q, log (p:ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
          intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
        refine hh.trans ?_
        rw [show (∑ p ∈ Q, log (p:ℝ)) = Chebyshev.theta ((2*n : ℕ) : ℝ) from
          (Chebyshev.theta_eq_sum_primesLE_log (2*n)).symm, Nat.cast_mul, Nat.cast_ofNat]
        exact Chebyshev.theta_le_log4_mul_x (by positivity)
      calc
        _ ≤ ∑ p ∈ Q \ V, (log (p:ℝ)) / ((n:ℝ)*(((a:ℝ)+1)*log 2)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := mem_sdiff.mp hp
          have hnp : (n:ℝ) ≤ p := by
            exact_mod_cast (show n ≤ p from le_of_not_ge (fun hp'' =>
              hp'.2 (Nat.mem_primesLE.mpr ⟨hp'',Nat.prime_of_mem_primesLE hp'.1⟩)))
          refine (inv_le_inv₀ (hn.trans_le hnp) hn).mpr hnp |>.trans ?_
          apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)*((a+1)*log 2))).mpr
          have hl := Real.log_le_log hn hnp
          rw [show (n:ℝ) = (2:ℝ)^(a+1) by simp [n], Real.log_pow, Nat.cast_succ] at hl
          rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
          exact hl
        _ = (∑ p ∈ Q \ V, log (p:ℝ)) / ((n:ℝ)*(((a:ℝ)+1)*log 2)) := by rw [Finset.sum_div]
        _ ≤ (log 4*(2*(n:ℝ))) / ((n:ℝ)*(((a:ℝ)+1)*log 2)) :=
          div_le_div_of_nonneg_right hsum (by positivity)
        _ = 4 / ((a:ℝ)+1) := by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
          field_simp [hn.ne',ha.ne',ht.ne']
          ring
    have H : (harmonic (a+1):ℝ) = (harmonic a:ℝ) + ((a:ℝ)+1)⁻¹ := by
      simp [harmonic_succ]
    change (∑ p ∈ V, (p:ℝ)⁻¹) ≤ _ at ih
    rw [show (2:ℕ)^(a+1+1) = 2*n by simp [n,pow_succ'], ← Finset.sum_sdiff hv, H]
    rw [div_eq_mul_inv] at h1
    linarith [h1, ih]

theorem primeRecip_le_log {P a : ℕ} (h : P ≤ 2^(a+1)) :
    (∑ p ∈ P.primesLE, (p:ℝ)⁻¹) ≤ 5 + 4*log (a:ℝ) := by
  have hi : (∑ p ∈ P.primesLE, (p:ℝ)⁻¹) ≤ ∑ p ∈ (2^(a+1):ℕ).primesLE, (p:ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono h) (by intros; positivity)
  linarith [hi, primeRecip_dyadic a, harmonic_le_one_add_log a]

theorem inverse_penalty (m : ℕ) (hm : 0 < m) :
    (∏ p ∈ m.primeFactors, (1-(p:ℝ)⁻¹)⁻¹) ≤ (harmonic m : ℝ)^2 := by
  classical
  let P := m.primeFactors
  have pprime (p : ℕ) (hp : p ∈ P) := Nat.prime_of_mem_primeFactors hp
  have h1 : (∏ p ∈ P, (1+(p:ℝ)⁻¹)) ≤ (harmonic m : ℝ) := by
    rw [Finset.prod_one_add, harmonic_real]
    let f (s : Finset ℕ) := ∏ p ∈ s, p
    have fi : Set.InjOn f P.powerset := by
      intro x hx y hy he
      exact (Nat.primeFactors_prod fun p hp => pprime p (mem_powerset.mp hx hp)).symm.trans
        ((congrArg Nat.primeFactors he).trans
        (Nat.primeFactors_prod fun p hp => pprime p (mem_powerset.mp hy hp)))
    have hsub : P.powerset.image f ⊆ Icc 1 m := by
      intro n hn
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
      have hdiv := (Finset.prod_dvd_prod_of_subset s P id (mem_powerset.mp hs)).trans
        (Nat.prod_primeFactors_dvd m)
      exact mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (pprime p (mem_powerset.mp hs hp)).pos,
        Nat.le_of_dvd hm hdiv⟩
    calc
      _ = ∑ n ∈ P.powerset.image f, (n:ℝ)⁻¹ := by
        rw [Finset.sum_image fi]
        simp only [f, Nat.cast_prod, Finset.prod_inv_distrib]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  calc
    _ ≤ ∏ p ∈ P, (1+(p:ℝ)⁻¹)^2 := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp' : (1:ℝ) < p := by exact_mod_cast (pprime p hp).one_lt
        apply inv_nonneg.mpr
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp'.le)
      · intro p hp
        let r := (p:ℝ)⁻¹
        have hr0 : 0 ≤ r := by positivity
        have hr : r ≤ (1:ℝ)/2 := by
          have hp' : (2:ℝ) ≤ p := by exact_mod_cast (pprime p hp).two_le
          simpa [r, one_div] using (inv_le_inv₀ (by positivity) (by norm_num : 0<(2:ℝ))).mpr hp' 
        have hr1 : 0 < 1-r := by linarith
        change (1-r)⁻¹ ≤ (1+r)^2
        apply (inv_le_iff_one_le_mul₀ hr1).mpr
        have hr2 := mul_le_mul_of_nonneg_left hr hr0
        have hr3 := mul_le_mul_of_nonneg_left hr (sq_nonneg r)
        nlinarith only [hr0,hr2,hr3]
    _ = (∏ p ∈ P, (1+(p:ℝ)⁻¹))^2 := Finset.prod_pow P 2 fun p => 1+(p:ℝ)⁻¹
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 _

end Pollack824


/- Bonferroni truncation and the tail of the multiplicative main term. -/

open Finset Filter
open scoped BigOperators

namespace Pollack824

def smallSubsets {A : Type*} (Q : Finset A) (r : ℕ) : Finset (Finset A) :=
  Q.powerset.filter fun s => s.card ≤ r

theorem truncated_binomial {A : Type*} (U : Finset A) (r : ℕ) :
    (∑ S ∈ smallSubsets U r, (-1 : ℝ)^S.card) =
      ∑ j ∈ range (r+1), (-1 : ℝ)^j * (U.card.choose j : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (r+1))
    (g := Finset.card) (fun x hx => by
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hsub : ((smallSubsets U r).filter fun S => S.card = j) = U.powersetCard j := by
    ext S
    simp only [smallSubsets, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2 ▸ Nat.le_of_lt_succ (mem_range.mp hj)⟩, h.2⟩⟩
  rw [hsub]
  calc
    _ = ∑ _S ∈ U.powersetCard j, (-1:ℝ)^j :=
      Finset.sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
    _ = _ := by simp [card_powersetCard, mul_comm]

theorem truncated_upper {A : Type*} [DecidableEq A] (U : Finset A) (r : ℕ) :
    (if U = ∅ then (1:ℝ) else 0) ≤
      ∑ S ∈ smallSubsets U (2*r), (-1 : ℝ)^S.card := by
  classical
  by_cases h : U = ∅
  · simp [h, smallSubsets, Finset.filter_singleton]
  rw [if_neg h, truncated_binomial]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using h : U.card ≠ 0)
  rw [hj]
  have he := @Int.alternating_sum_range_choose_eq_choose j (2*r)
  have hm : (∑ k ∈ range (2*r+1), ((-1:ℝ)^k * ((j+1).choose k : ℝ))) =
      (-1:ℝ)^(2*r) * (j.choose (2*r) : ℝ) := by
    exact_mod_cast he
  rw [hm, pow_mul]
  norm_num

section Sift
variable (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]

def violates (S : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (range X).filter fun x => ∀ p ∈ S, bad p x

def sifted (X : ℕ) : Finset ℕ :=
  (range X).filter fun x => ∀ p ∈ Q, ¬bad p x

theorem bonferroni (X r : ℕ) :
    ((sifted Q bad X).card : ℝ) ≤
      ∑ S ∈ smallSubsets Q (2*r), (-1:ℝ)^S.card * ((violates bad S X).card : ℝ) := by
  classical
  have sum_card_filter (P : ℕ → Prop) [DecidablePred P] :
      (((range X).filter P).card : ℝ) = ∑ x ∈ range X, if P x then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [sifted, violates, sum_card_filter, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx => ?_
  let U := Q.filter fun p => bad p x
  have hU : U = ∅ ↔ ∀ p ∈ Q, ¬bad p x := by
    simp [U, Finset.eq_empty_iff_forall_notMem]
  simp_rw [mul_ite, mul_one, mul_zero, ← sum_filter]
  have he : ((smallSubsets Q (2*r)).filter fun S => ∀ p ∈ S, bad p x) =
      smallSubsets U (2*r) := by
    ext S
    simp only [smallSubsets, mem_filter, mem_powerset, U]
    constructor
    · rintro ⟨⟨hq, hc⟩, hb⟩
      exact ⟨fun p hp => mem_filter.mpr ⟨hq hp, hb p hp⟩, hc⟩
    · rintro ⟨hu, hc⟩
      exact ⟨⟨fun p hp => (mem_filter.mp (hu hp)).1, hc⟩,
        fun p hp => (mem_filter.mp (hu hp)).2⟩
  rw [he]
  simpa only [hU] using truncated_upper U r

end Sift

theorem truncated_main (Q : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ Q, 0 ≤ f p) (r : ℕ) :
    (∑ S ∈ smallSubsets Q r, (-1:ℝ)^S.card * ∏ p ∈ S, f p) ≤
      (∏ p ∈ Q, (1-f p)) + (1/2:ℝ)^r * ∏ p ∈ Q, (1+2*f p) := by
  classical
  let T := smallSubsets Q r
  have hT : T ⊆ Q.powerset := filter_subset _ _
  let a (S : Finset ℕ) := (-1:ℝ)^S.card * ∏ p ∈ S, f p
  rw [show (∏ p ∈ Q, (1-f p)) = ∑ S ∈ Q.powerset, a S by
    simp_rw [sub_eq_add_neg, Finset.prod_one_add, Finset.prod_neg, a]]
  change (∑ S ∈ T, a S) ≤ (∑ S ∈ Q.powerset, a S) + _
  rw [← Finset.sum_sdiff hT]
  suffices ht : (∑ S ∈ Q.powerset \ T, - a S) ≤
      (1/2:ℝ)^r * ∏ p ∈ Q, (1+2*f p) by
    rw [sum_neg_distrib] at ht
    linarith
  calc
    _ ≤ ∑ S ∈ Q.powerset \ T, (1/2:ℝ)^r * ∏ p ∈ S, (2*f p) := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hSQ : S ⊆ Q := mem_powerset.mp (mem_sdiff.mp hS).1
      have hcard : r ≤ S.card := by
        by_contra! hn
        exact (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨mem_powerset.mpr hSQ, hn.le⟩)
      have hn : 0 ≤ ∏ p ∈ S, f p := Finset.prod_nonneg (fun p hp => hf p (hSQ hp))
      have hle : (∏ p ∈ S, f p) ≤ (1/2:ℝ)^r * ∏ p ∈ S, (2*f p) := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, ← mul_assoc]
        have hpow : (2:ℝ)^r ≤ 2^S.card := pow_le_pow_right₀ (by norm_num) hcard
        have hh : 1 ≤ (1/2:ℝ)^r * 2^S.card := by
          rw [one_div, inv_pow]
          exact (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using hpow)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hn
      refine (le_trans ?_ hle)
      have habs : |(-1:ℝ)^S.card| = 1 := by simp [abs_pow]
      calc
        -a S ≤ |a S| := neg_le_abs _
        _ = _ := by simp only [a, abs_mul, habs, abs_of_nonneg hn, one_mul]
    _ ≤ ∑ S ∈ Q.powerset, (1/2:ℝ)^r * ∏ p ∈ S, (2*f p) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun S hS _ => ?_
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp =>
        mul_nonneg (by norm_num) (hf p (mem_powerset.mp hS hp)))
    _ = _ := by rw [← mul_sum, Finset.prod_one_add]

end Pollack824


/- Residue counts used by the upper sieve for two linear forms. -/

open Finset Filter
open scoped BigOperators

namespace Pollack824

abbrev rootBad (a p : ℕ) (x : ZMod p) : Prop :=
  x = 0 ∨ (a : ZMod p) * x = 1

abbrev linBad (a p x : ℕ) : Prop := rootBad a p (x : ZMod p)

theorem two_roots (a p : ℕ) [NeZero p] (hp : p.Prime) (ha : ¬p ∣ a) :
    Fintype.card {x : ZMod p // rootBad a p x} = 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnz : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hne : (0 : ZMod p) ≠ (a : ZMod p)⁻¹ := (inv_ne_zero hnz).symm
  refine (Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (ZMod p))
    (q := fun x => x = 0 ∨ x = (a : ZMod p)⁻¹) ?_)).trans
    (Fintype.card_subtype_eq_or_eq_of_ne hne)
  intro x
  change (x = 0 ∨ (a : ZMod p) * x = 1) ↔ (x = 0 ∨ x = (a : ZMod p)⁻¹)
  apply or_congr Iff.rfl
  constructor
  · intro h
    exact mul_left_cancel₀ hnz (h.trans (mul_inv_cancel₀ hnz).symm)
  · rintro rfl
    exact mul_inv_cancel₀ hnz

theorem complete_residue_count (a : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ a) :
    (violates (linBad a) S (∏ p ∈ S, p)).card = 2^S.card := by
  classical
  let pp (p : S) : ℕ := p.val
  let d := ∏ p : S, pp p
  have hd : d = ∏ p ∈ S, p := Finset.prod_coe_sort (s := S) (f := id)
  have _ : NeZero d := ⟨Finset.prod_ne_zero_iff.mpr fun p _ => (hs p p.2).1.ne_zero⟩
  have _ (p : S) : NeZero (pp p) := ⟨(hs p p.2).1.ne_zero⟩
  have hc : Pairwise (Function.onFun Nat.Coprime pp) := by
    intro p q hpq
    exact (Nat.coprime_primes (hs p p.2).1 (hs q q.2).1).mpr
      (fun h => hpq (Subtype.ext h))
  let e := ZMod.prodEquivPi pp hc
  have he (x : ℕ) (p : S) : e (x : ZMod d) p = (x : ZMod (pp p)) := by
    change ZMod.prodEquivPi pp hc _ _ = _
    rw [ZMod.prodEquivPi_apply, map_natCast]
  have hcast (x : ZMod d) (p : S) : e x p = (x.val : ZMod (pp p)) := by
    rw [← he x.val p, ZMod.natCast_zmod_val]
  rw [← hd, ← Fintype.card_coe]
  let c : (violates (linBad a) S d) ≃ (∀ p : S, {x : ZMod (pp p) // rootBad a (pp p) x}) :=
    { toFun := fun r p => ⟨e (r.val : ZMod d) p, by
        rw [he]
        exact (mem_filter.mp r.2).2 p p.2⟩
      invFun := fun f => ⟨(e.symm (fun p => (f p).val)).val, by
        refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), fun p hp => ?_⟩
        let j : S := ⟨p,hp⟩
        change rootBad a (pp j) ((e.symm fun p => (f p).val).val : ZMod (pp j))
        rw [← hcast, e.apply_symm_apply]
        exact (f j).2⟩
      left_inv := by
        intro r
        apply Subtype.ext
        simp only [RingEquiv.symm_apply_apply, ZMod.val_natCast]
        exact Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp r.2).1)
      right_inv := by
        intro f
        funext p
        apply Subtype.ext
        simp only [ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply] }
  rw [Fintype.card_congr c, Fintype.card_pi]
  rw [Finset.prod_eq_pow_card (b := 2) (fun p _ => two_roots a (pp p) (hs p p.2).1 (hs p p.2).2)]
  simp

theorem count_periodic (f : ℕ → Prop) [DecidablePred f] {d : ℕ} (hd : 0 < d)
    (hf : ∀ x, f (x%d) ↔ f x) (X : ℕ) :
    |(((range X).filter f).card : ℝ) -
      (X : ℝ) / d * (((range d).filter f).card : ℝ)| ≤ (((range d).filter f).card : ℝ) := by
  classical
  let A := (range X).filter f
  let D := (range d).filter f
  let q := X/d
  have hdiv : X < (q+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hlo : q*d ≤ X := Nat.div_mul_le_self X d
  have h1 : A.card ≤ (q+1)*D.card := by
    rw [← card_range (q+1), ← card_product]
    apply Finset.card_le_card_of_injOn (fun x : ℕ => (x/d,x%d))
    · intro x hx
      obtain ⟨hx, hf'⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
        ((mem_range.mp hx).trans hdiv)), mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ hd), (hf x).mpr hf'⟩⟩
    · intro x _ y _ h
      have he := Prod.mk.inj h
      rw [← Nat.div_add_mod x d, ← Nat.div_add_mod y d, he.1, he.2]
  have h2 : q*D.card ≤ A.card := by
    rw [← card_range q, ← card_product]
    apply Finset.card_le_card_of_injOn (fun v : ℕ×ℕ => d*v.1+v.2)
    · rintro ⟨u,v⟩ h
      obtain ⟨hu,hv⟩ := mem_product.mp h
      have hu' := mem_range.mp hu
      have hv' := mem_range.mp (mem_filter.mp hv).1
      refine mem_filter.mpr ⟨mem_range.mpr ?_, (hf _).mp ?_⟩
      · have hle := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hu')
        rw [Nat.mul_succ] at hle
        have h' : d*q ≤ X := by simpa [Nat.mul_comm] using hlo
        exact (Nat.add_lt_add_left hv' (d*u)).trans_le (hle.trans h')
      · simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hv'] using (mem_filter.mp hv).2
    · rintro ⟨u,v⟩ hu ⟨i,j⟩ hj e
      have hv := mem_range.mp (mem_filter.mp (mem_product.mp hu).2).1
      have hj' := mem_range.mp (mem_filter.mp (mem_product.mp hj).2).1
      change d*u+v = d*i+j at e
      have hq := congrArg (fun x : ℕ => x / d) e
      have hr := congrArg (fun x : ℕ => x % d) e
      simpa [Nat.mul_add_div hd, Nat.mul_add_mod, Nat.div_eq_of_lt hv,
        Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hj', Prod.mk.injEq] using And.intro hq hr
  change |(A.card:ℝ) - (X:ℝ)/d*(D.card:ℝ)| ≤ D.card
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq : (q:ℝ) ≤ (X:ℝ)/d := (le_div_iff₀ hd').mpr (by exact_mod_cast hlo)
  have hq' : (X:ℝ)/d ≤ (q:ℝ)+1 := (div_le_iff₀ hd').mpr (by exact_mod_cast hdiv.le)
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_right hq' (show 0 ≤ (D.card:ℝ) by positivity)
    have hh : (q:ℝ) * (D.card:ℝ) ≤ A.card := by exact_mod_cast h2
    linarith
  · have h := mul_le_mul_of_nonneg_right hq (show 0 ≤ (D.card:ℝ) by positivity)
    have hh : (A.card:ℝ) ≤ ((q:ℝ)+1) * D.card := by exact_mod_cast h1
    linarith

theorem residue_remainder (a : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ a) (X : ℕ) :
    |((violates (linBad a) S X).card : ℝ) -
      (X : ℝ) * ∏ p ∈ S, (2 / (p:ℝ))| ≤ (2:ℝ)^S.card := by
  let d := ∏ p ∈ S, p
  have hd : 0 < d := Finset.prod_pos fun p hp => (hs p hp).1.pos
  let f (x : ℕ) := ∀ p ∈ S, linBad a p x
  have hp : ∀ x, f (x % d) ↔ f x := by
    intro x
    have he (p : ℕ) (h : p ∈ S) : ((x % d : ℕ) : ZMod p) = (x : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact (Nat.mod_modEq x d).of_dvd (Finset.dvd_prod_of_mem id h)
    simp only [f, linBad, rootBad]
    exact forall_congr' fun p => forall_congr' fun h => by rw [he p h]
  have he := count_periodic f hd hp X
  change |((violates (linBad a) S X).card : ℝ) -
    (X : ℝ) / d * ((violates (linBad a) S d).card : ℝ)| ≤
    ((violates (linBad a) S d).card : ℝ) at he
  rw [show d = ∏ p ∈ S,p from rfl, complete_residue_count a S hs] at he
  push_cast at he
  simpa [Finset.prod_div_distrib, Finset.prod_const, div_mul_eq_mul_div, mul_div_assoc] using he

end Pollack824


/- An explicit upper bound for two simultaneous linear primality conditions. -/

open Finset Filter
open scoped BigOperators

namespace Pollack824

def sieveBases (P a : ℕ) : Finset ℕ :=
  P.primesLE.filter fun p => ¬p ∣ 2*a

theorem bound_sieve_error (Q : Finset ℕ) (P R : ℕ) (hP : 1 ≤ P)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ P) :
    (∑ S ∈ smallSubsets Q R, (2:ℝ)^S.card) ≤ 2*(P:ℝ)^(2*R) := by
  classical
  let T := smallSubsets Q R
  let B := P^R
  have prod_bound (S : Finset ℕ) (hS : S ∈ T) :
      2^S.card ≤ (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ≤ B := by
    obtain ⟨hsub, hcard⟩ := mem_filter.mp hS
    have hp (a : ℕ) (ha : a ∈ S) := hQ a (mem_powerset.mp hsub ha)
    constructor
    · simpa using Finset.prod_le_prod' (f := fun _ : ℕ => 2) (g := id)
        (s := S) (fun p hp' => (hp p hp').1.two_le)
    · have h := Finset.prod_le_prod' (f := id) (g := fun _ : ℕ => P)
        (s := S) (fun p hp' => (hp p hp').2)
      exact (by simpa using h : (∏ p ∈ S, p) ≤ P^S.card).trans
        (Nat.pow_le_pow_right (by omega) hcard)
  have hc : T.card ≤ B+1 := by
    rw [← card_range (B+1)]
    apply Finset.card_le_card_of_injOn (fun S : Finset ℕ => ∏ p ∈ S,p)
    · intro S hS
      exact mem_range.mpr (Nat.lt_succ_of_le (prod_bound S hS).2)
    · intro U hU V hV h
      have hu : ∀ p ∈ U, Nat.Prime p := fun p hp =>
        (hQ p (mem_powerset.mp (mem_filter.mp hU).1 hp)).1
      have hv : ∀ p ∈ V, Nat.Prime p := fun p hp =>
        (hQ p (mem_powerset.mp (mem_filter.mp hV).1 hp)).1
      simpa only [Nat.primeFactors_prod hu, Nat.primeFactors_prod hv] using congrArg Nat.primeFactors h
  have hb : 1 ≤ B := one_le_pow₀ hP
  calc
    _ ≤ ∑ _S ∈ T, (B : ℝ) := Finset.sum_le_sum fun S hS => by
      exact_mod_cast (prod_bound S hS).1.trans (prod_bound S hS).2
    _ = (T.card:ℝ) * B := by simp
    _ ≤ ((B:ℝ)+1) * B := by gcongr; exact_mod_cast hc
    _ ≤ 2*(P:ℝ)^(2*R) := by
      have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
      have he : (B:ℝ) = (P:ℝ)^R := by norm_cast
      rw [mul_comm 2 R, pow_mul, ← he, pow_two]
      nlinarith only [mul_le_mul_of_nonneg_right hb' (show (0:ℝ) ≤ B by positivity)]

theorem two_linear_sieve (P a X r : ℕ) (hP : 1 ≤ P) :
    ((sifted (sieveBases P a) (linBad a) X).card : ℝ) ≤
      (X:ℝ)*((∏ p ∈ sieveBases P a, (1-2/(p:ℝ))) +
        (1/2:ℝ)^(2*r) * ∏ p ∈ sieveBases P a, (1+4/(p:ℝ))) + 2*(P:ℝ)^(4*r) := by
  classical
  let Q := sieveBases P a
  let T := smallSubsets Q (2*r)
  let ν (p : ℕ) := 2/(p:ℝ)
  have ht (S : Finset ℕ) (h : S ∈ T) : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ a := by
    intro p hp
    have hq := mem_powerset.mp (mem_filter.mp h).1 hp
    obtain ⟨hh, hh'⟩ := mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primesLE hh, fun ha => hh' (dvd_mul_of_dvd_right ha 2)⟩
  have hterm (S : Finset ℕ) (hS : S ∈ T) :
      (-1:ℝ)^S.card * ((violates (linBad a) S X).card : ℝ) ≤
        (X:ℝ)*((-1:ℝ)^S.card * ∏ p ∈ S, ν p) + (2:ℝ)^S.card := by
    have h := residue_remainder a S (ht S hS) X
    let c : ℝ := (violates (linBad a) S X).card
    let d : ℝ := ∏ p ∈ S, ν p
    have he : (-1:ℝ)^S.card * (c - X*d) ≤ (2:ℝ)^S.card := by
      calc
        _ ≤ |(-1:ℝ)^S.card * (c-X*d)| := le_abs_self _
        _ = |c-X*d| := by simp [abs_mul, abs_pow]
        _ ≤ _ := h
    change (-1:ℝ)^S.card*c ≤ X*((-1:ℝ)^S.card*d)+2^S.card
    linarith only [he]
  have h0 := bonferroni Q (linBad a) X r
  have h1 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 := truncated_main Q ν (fun p _ => by dsimp [ν]; positivity) (2*r)
  have h3 := bound_sieve_error Q P (2*r) hP fun p hp =>
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, Nat.le_of_mem_primesLE (mem_filter.mp hp).1⟩
  have h4 := h0.trans (h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) h3))
  norm_num [Q, ν, mul_div_assoc', show 2*(2*r) = 4*r by omega] at h4
  exact h4

end Pollack824


/- Bounding the main term of the two linear forms sieve. -/

open Finset Filter Real
open scoped BigOperators

namespace Pollack824

noncomputable def eulerFactor (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹

theorem eulerFactor_bounds {p : ℕ} (hp : p.Prime) :
    (1/2:ℝ) ≤ eulerFactor p ∧ eulerFactor p ≤ 1 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hi : (p:ℝ)⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ (by positivity) (by norm_num)).mpr hp'
  have hn : 0 ≤ (p:ℝ)⁻¹ := by positivity
  unfold eulerFactor
  norm_num at hi ⊢
  all_goals linarith

theorem inv_euler_bounds {p : ℕ} (hp : p.Prime) :
    1 ≤ (eulerFactor p)⁻¹ ∧ (eulerFactor p)⁻¹ ≤ 2 := by
  have h := eulerFactor_bounds hp
  have hp0 : 0 < eulerFactor p := (by norm_num : (0:ℝ)<1/2).trans_le h.1
  constructor
  · simpa using (inv_le_inv₀ one_pos hp0).mpr h.2
  · have he := (inv_le_inv₀ hp0 (by norm_num : (0:ℝ)<1/2)).mpr h.1
    norm_num at he
    exact he

theorem penalty_mul (m q : ℕ) (hm : 0 < m) (hq : q = 1 ∨ q.Prime) :
    (∏ p ∈ (2*(m*q)).primeFactors, (eulerFactor p)⁻¹) ≤ 2*(harmonic (2*m) : ℝ)^2 := by
  have h := inverse_penalty (2*m) (by positivity : 0 < 2*m)
  change (∏ p ∈ (2*m).primeFactors, (eulerFactor p)⁻¹) ≤ _ at h
  rcases hq with rfl | hq
  · simp only [mul_one]
    nlinarith [sq_nonneg (harmonic (2*m):ℝ)]
  rw [← mul_assoc, Nat.primeFactors_mul (by positivity) hq.ne_zero, hq.primeFactors]
  by_cases hmem : q ∈ (2*m).primeFactors
  · rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem)]
    nlinarith [sq_nonneg (harmonic (2*m):ℝ)]
  · rw [Finset.prod_union (Finset.disjoint_singleton_right.mpr hmem), prod_singleton]
    exact mul_comm (2:ℝ) _ ▸ mul_le_mul h (inv_euler_bounds hq).2
      (by have := inv_euler_bounds hq; linarith) (sq_nonneg _)

theorem two_linear_rate (P M m q X r : ℕ) (hP : 1 < P)
    (hm : m ∈ Icc 1 M) (hq : q = 1 ∨ q.Prime)
    (S : ℝ) (hS : (∑ p ∈ P.primesLE, (p:ℝ)⁻¹) ≤ S) :
    ((sifted (sieveBases P (m*q)) (linBad (m*q)) X).card : ℝ) ≤
      (X:ℝ)*((2*(1+log (2*(M:ℝ)))^2 / log (P:ℝ))^2 +
        (1/2:ℝ)^(2*r) * exp (4*S)) + 2*(P:ℝ)^(4*r) := by
  classical
  let A := sieveBases P (m*q)
  let F := P.primesLE
  let D := F \ A
  have hA : A ⊆ F := Finset.filter_subset _ _
  have hD : D ⊆ F := Finset.sdiff_subset
  have h₀ (p : ℕ) (hp : p ∈ F) : 0 < eulerFactor p :=
    (by norm_num : (0:ℝ)<1/2).trans_le (eulerFactor_bounds (Nat.prime_of_mem_primesLE hp)).1
  have hDpos : 0 < ∏ p ∈ D, eulerFactor p := Finset.prod_pos fun p hp => h₀ p (hD hp)
  have hFpos : 0 < ∏ p ∈ F, eulerFactor p := Finset.prod_pos h₀
  have hlog : 0 < log (P:ℝ) := Real.log_pos (by exact_mod_cast hP)
  have heuler : (∏ p ∈ F, eulerFactor p) ≤ (log (P:ℝ))⁻¹ := by
    have h := log_le_harmonic_floor (P:ℝ) (by positivity)
    rw [Nat.floor_natCast] at h
    have hh := h.trans (primeEuler_lower P)
    change _ ≤ ∏ p ∈ F, (eulerFactor p)⁻¹ at hh
    rw [Finset.prod_inv_distrib] at hh
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hFpos) hlog).mpr hh
  have hMpos : 0 < M := (mem_Icc.mp hm).1.trans (mem_Icc.mp hm).2
  have hmpos : 0 < m := (mem_Icc.mp hm).1
  have hpen : (∏ p ∈ D, (eulerFactor p)⁻¹) ≤ 2*(1+log (2*(M:ℝ)))^2 := by
    have hsub : D ⊆ (2*(m*q)).primeFactors := by
      intro p hp
      have h := mem_sdiff.mp hp
      have hp' : p ∣ 2*(m*q) := by
        by_contra hn
        exact h.2 (mem_filter.mpr ⟨h.1,hn⟩)
      have hq0 : q ≠ 0 := hq.elim (by rintro rfl; exact one_ne_zero) Nat.Prime.ne_zero
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE h.1, hp', by positivity⟩
    have h := penalty_mul m q hmpos hq
    have hh : (harmonic (2*m) : ℝ) ≤ 1+log (2*(M:ℝ)) := by
      refine (harmonic_le_one_add_log (2*m)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact_mod_cast (mem_Icc.mp hm).2
    calc
      _ ≤ ∏ p ∈ (2*(m*q)).primeFactors, (eulerFactor p)⁻¹ :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          (fun p hp => (zero_le_one.trans (inv_euler_bounds (Nat.prime_of_mem_primeFactors (hsub hp))).1))
          (fun p hp _ => (inv_euler_bounds (Nat.prime_of_mem_primeFactors hp)).1)
      _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (harmonic_real_nonneg _) hh _) (by norm_num))
  have hAprod : (∏ p ∈ A, eulerFactor p) ≤ 2*(1+log (2*(M:ℝ)))^2 / log (P:ℝ) := by
    have he := Finset.prod_sdiff hA (f := eulerFactor)
    have hh : (∏ p ∈ A, eulerFactor p) = (∏ p ∈ F, eulerFactor p) *
        (∏ p ∈ D, (eulerFactor p)⁻¹) := by
      rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, eq_div_iff_mul_eq hDpos.ne', mul_comm]
      exact he
    rw [hh, div_eq_mul_inv, mul_comm]
    exact mul_le_mul hpen heuler hFpos.le (by positivity)
  have haProd : (∏ p ∈ A, (1-2/(p:ℝ))) ≤ (2*(1+log (2*(M:ℝ)))^2 / log (P:ℝ))^2 := by
    calc
      _ ≤ ∏ p ∈ A, (eulerFactor p)^2 := by
        apply Finset.prod_le_prod
        · intro p hp
          have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE (hA hp)).two_le
          exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp2)
        · intro p hp
          dsimp [eulerFactor]
          rw [div_eq_mul_inv]
          nlinarith only [sq_nonneg ((p:ℝ)⁻¹)]
      _ = (∏ p ∈ A, eulerFactor p)^2 := Finset.prod_pow _ _ _
      _ ≤ _ := pow_le_pow_left₀ (Finset.prod_nonneg fun p hp => (h₀ _ (hA hp)).le) hAprod _
  have htProd : (∏ p ∈ A, (1+4/(p:ℝ))) ≤ exp (4*S) := by
    calc
      _ ≤ ∏ p ∈ A, exp (4/(p:ℝ)) := by
        apply Finset.prod_le_prod (fun p hp => by positivity)
        exact fun p _ => by simpa [add_comm] using Real.add_one_le_exp (4/(p:ℝ))
      _ = exp (4*(∑ p ∈ A, (p:ℝ)⁻¹)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        simp [div_eq_mul_inv]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hA (by intros; positivity)).trans hS) (by norm_num))
  refine (two_linear_sieve P (m*q) X r hP.le).trans ?_
  gcongr

end Pollack824


/- Prime successors that are too expensive for the weight count lie in two simple patterns. -/

open Finset Filter Real
open scoped BigOperators

namespace Pollack824

def retained (z p : ℕ) : Prop :=
  3 ≤ (largeFactors z (p+1).primeFactorsList).length ∨
    z^3 ≤ smallFactorProd z (p+1).primeFactorsList

instance (z : ℕ) : DecidablePred (retained z) := fun p =>
  inferInstanceAs (Decidable (3 ≤ (largeFactors z (p+1).primeFactorsList).length ∨
    z^3 ≤ smallFactorProd z (p+1).primeFactorsList))

theorem retained_weight {z p : ℕ} (hz : 1 ≤ z) (hp : retained z p) :
    (z:ℝ)^3 / ((p:ℝ)+1) ≤ primeWeight (weight z) (p+1) := by
  rw [primeWeight_list]
  have h := factor_weight_formula z (p+1).primeFactorsList
    (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).pos)
  rw [Nat.prod_primeFactorsList (Nat.succ_ne_zero _), Nat.cast_succ] at h
  apply (div_le_iff₀ (by positivity)).mpr
  rw [h]
  have hm : 1 ≤ smallFactorProd z (p+1).primeFactorsList :=
    List.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hq).1).pos)
  rcases hp with hl | hs
  · have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
    exact (pow_le_pow_right₀ hz' hl).trans (le_mul_of_one_le_left
      (by positivity) (by exact_mod_cast hm))
  · have he : (z:ℝ)^3 ≤ (smallFactorProd z (p+1).primeFactorsList:ℝ) := by exact_mod_cast hs
    exact he.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hz)))

def linearValues (P Y a : ℕ) : Finset ℕ :=
  (sifted (sieveBases P a) (linBad a) ((Y+1)/a+1)).image fun r => a*r-1

theorem linear_mem {P Y a p r : ℕ} (ha : 0 < a) (hp : p.Prime) (hr : r.Prime)
    (hpp : P < p) (hrp : P < r) (hy : p ≤ Y) (he : p+1 = a*r) :
    p ∈ linearValues P Y a := by
  apply mem_image.mpr
  refine ⟨r, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, by omega⟩
  · have hd : r ≤ (Y+1)/a := (Nat.le_div_iff_mul_le ha).mpr (by
      rw [mul_comm, ← he]; omega)
    omega
  · intro b hb
    have hbp := Nat.mem_primesLE.mp (mem_filter.mp hb).1
    have hbnd {t : ℕ} (ht : t.Prime) (hbt : P < t) : ¬b ∣ t := by
      intro hd
      rcases (Nat.dvd_prime ht).mp hd with h | h
      · exact hbp.2.ne_one h
      · omega
    rintro (h | h)
    · exact hbnd hr hrp ((ZMod.natCast_eq_zero_iff _ _).mp h)
    · rw [← Nat.cast_mul, ← he, Nat.cast_add, Nat.cast_one, add_eq_right] at h
      exact hbnd hp hpp ((ZMod.natCast_eq_zero_iff _ _).mp h)

def cofactors (M W : ℕ) : Finset (ℕ×ℕ) :=
  Icc 1 M ×ˢ insert 1 W.primesLE

def exceptions (Y z : ℕ) : Finset ℕ :=
  Y.primesLE.filter fun p => ¬ retained z p

theorem exception_cover (P Y z W : ℕ) (hP : 1 ≤ P) (hW : Y+1 ≤ W^2) :
    exceptions Y z ⊆
      range (z^3*P^2+1) ∪ (cofactors (z^3) W).biUnion (fun c => linearValues P Y (c.1*c.2)) := by
  classical
  intro p hp
  obtain ⟨hprime, hexc⟩ := mem_filter.mp hp
  obtain ⟨hpY, pp⟩ := Nat.mem_primesLE.mp hprime
  by_cases h : p ≤ z^3*P^2
  · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le h))
  have hbig : z^3*P^2 < p := by omega
  let l := (p+1).primeFactorsList
  let m := smallFactorProd z l
  let L := largeFactors z l
  have hm0 : 0 < m :=
    List.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hq).1).pos)
  have hm : m ≤ z^3 := by
    apply le_of_not_ge
    exact fun hh => hexc (Or.inr hh)
  have hL : L.length < 3 := lt_of_not_ge (fun hh => hexc (Or.inl hh))
  have hf : p+1 = m * L.prod := by
    rw [← factor_split z l]
    exact (Nat.prod_primeFactorsList (Nat.succ_ne_zero _)).symm
  have pr (q : ℕ) (hq : q ∈ L) : q.Prime :=
    Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hq).1
  have hz : 1 ≤ z^3 := hm0.trans_le hm
  have hpP : P < p := by
    exact ((Nat.le_self_pow (by decide : 2 ≠ 0) P).trans
      (Nat.le_mul_of_pos_left (P^2) hz)).trans_lt hbig
  have out (q r : ℕ) (hq : q = 1 ∨ q ∈ W.primesLE) (hr : r.Prime) (hrP : P < r)
      (he : p+1 = (m*q)*r) :
      p ∈ (cofactors (z^3) W).biUnion (fun c => linearValues P Y (c.1*c.2)) := by
    have hq0 : 0 < q := hq.elim (by rintro rfl; decide) (fun hq => (Nat.prime_of_mem_primesLE hq).pos)
    exact mem_biUnion.mpr ⟨(m,q), mem_product.mpr ⟨mem_Icc.mpr ⟨hm0,hm⟩,
      mem_insert.mpr hq⟩, linear_mem (Nat.mul_pos hm0 hq0) pp hr hpP hrP hpY he⟩
  refine mem_union_right _ ?_
  cases hE : L with
  | nil =>
    simp only [hE, List.prod_nil, mul_one] at hf
    have he : z^3 ≤ z^3*P^2 := Nat.le_mul_of_pos_right _ (pow_pos hP _)
    omega
  | cons q tail =>
    cases tail with
    | nil =>
      have hpq : p+1 = m*q := by simpa [hE] using hf
      have hqP : P < q := by
        by_contra! hh
        have hk : m*q ≤ z^3*P^2 := Nat.mul_le_mul hm (hh.trans (Nat.le_self_pow (by decide) _))
        omega
      exact out 1 q (Or.inl rfl) (pr q (by simp [hE])) hqP (by simpa using hpq)
    | cons r tail =>
      cases tail with
      | nil =>
        have hqr : p+1 = (m*q)*r := by simpa [hE, mul_assoc] using hf
        have go (q r : ℕ) (qpr : q.Prime) (rpr : r.Prime) (hord : q ≤ r)
            (he : p+1 = (m*q)*r) :
            p ∈ (cofactors (z^3) W).biUnion (fun c => linearValues P Y (c.1*c.2)) := by
          have hrP : P < r := by
            by_contra! hh
            have hh' : q*r ≤ P^2 := by rw [pow_two]; exact Nat.mul_le_mul (hord.trans hh) hh
            have hk : (m*q)*r ≤ z^3*P^2 := by rw [mul_assoc]; exact Nat.mul_le_mul hm hh'
            omega
          have hqW : q ≤ W := by
            apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
            have h₁ : q^2 ≤ q*r := by rw [pow_two]; exact Nat.mul_le_mul_left _ hord
            have h₂ : q*r ≤ (m*q)*r := by
              rw [mul_assoc]
              exact Nat.le_mul_of_pos_left _ hm0
            exact h₁.trans (h₂.trans (he ▸ (Nat.succ_le_succ hpY).trans hW))
          exact out q r (Or.inr (Nat.mem_primesLE.mpr ⟨hqW,qpr⟩)) rpr hrP he
        have qpr := pr q (by simp [hE])
        have rpr := pr r (by simp [hE])
        rcases le_total q r with ho|ho
        · exact go q r qpr rpr ho hqr
        · exact go r q rpr qpr ho (by rw [hqr, mul_assoc, mul_comm q r, ← mul_assoc])
      | cons s tail =>
        simp [hE] at hL
        omega

noncomputable def densityRate (P M r : ℕ) (S : ℝ) : ℝ :=
  (2*(1+log (2*(M:ℝ)))^2 / log (P:ℝ))^2 + (1/2:ℝ)^(2*r) * exp (4*S)

theorem bound_pattern_union (P Y M W r : ℕ) (hP : 1 < P) (hW : 1 ≤ W)
    (_hM : 1 ≤ M) (hY : 1 ≤ Y) (hMW : M*W ≤ Y+1)
    (S T : ℝ) (hS : (∑ p ∈ P.primesLE, (p:ℝ)⁻¹) ≤ S)
    (hT : (∑ p ∈ W.primesLE, (p:ℝ)⁻¹) ≤ T) :
    (((cofactors M W).biUnion fun c => linearValues P Y (c.1*c.2)).card : ℝ) ≤
      4*(Y:ℝ)*densityRate P M r S*(1+log M)*(1+T) + 2*(M:ℝ)*W*(P:ℝ)^(4*r) := by
  classical
  let Q := insert 1 W.primesLE
  let C := cofactors M W
  let rate := densityRate P M r S
  let E := 2*(P:ℝ)^(4*r)
  have hrate : 0 ≤ rate := by unfold rate densityRate; positivity
  have each (c : ℕ×ℕ) (hc : c ∈ C) :
      ((linearValues P Y (c.1*c.2)).card : ℝ) ≤
        4*(Y:ℝ)*rate*((c.1:ℝ)⁻¹*(c.2:ℝ)⁻¹) + E := by
    obtain ⟨hm,hq⟩ := mem_product.mp hc
    have hq' : c.2 = 1 ∨ c.2.Prime := (mem_insert.mp hq).imp id Nat.prime_of_mem_primesLE
    have hq₀ : 0 < c.2 := hq'.elim (by rintro h; omega) Nat.Prime.pos
    have hqW : c.2 ≤ W := (mem_insert.mp hq).elim (by rintro h; omega) Nat.le_of_mem_primesLE
    let a := c.1*c.2
    have ha : 0 < a := Nat.mul_pos (mem_Icc.mp hm).1 hq₀
    have ha' : a ≤ Y+1 := (Nat.mul_le_mul (mem_Icc.mp hm).2 hqW).trans hMW
    have hX : (((Y+1)/a+1 : ℕ) : ℝ) ≤ 4*(Y:ℝ)/(a:ℝ) := by
      have hap : (0:ℝ) < a := by exact_mod_cast ha
      have h0 : ((((Y+1)/a : ℕ):ℝ)*(a:ℝ)) ≤ (Y:ℝ)+1 := by
        exact_mod_cast Nat.div_mul_le_self (Y+1) a
      have h1 : (a:ℝ) ≤ (Y:ℝ)+1 := by exact_mod_cast ha'
      have h2 : (1:ℝ) ≤ Y := by exact_mod_cast hY
      apply (le_div_iff₀ hap).mpr
      push_cast
      linarith only [h0,h1,h2]
    calc
      _ ≤ ((sifted (sieveBases P a) (linBad a) ((Y+1)/a+1)).card:ℝ) := by
        exact_mod_cast (Finset.card_image_le :
          (linearValues P Y a).card ≤ _)
      _ ≤ (((Y+1)/a+1 : ℕ) : ℝ)*rate + E :=
        two_linear_rate P M c.1 c.2 _ r hP hm hq' S hS
      _ ≤ (4*(Y:ℝ)/(a:ℝ))*rate + E := by gcongr
      _ = _ := by
        simp only [a, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
        ring
  have hQcard : Q.card ≤ W := by
    have h : Q ⊆ Icc 1 W := by
      intro q hq
      rcases mem_insert.mp hq with rfl|hh
      · exact mem_Icc.mpr ⟨le_rfl,hW⟩
      · exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hh).pos,Nat.le_of_mem_primesLE hh⟩
    simpa using Finset.card_le_card h
  have hc : C.card ≤ M*W := by
    change (Icc 1 M ×ˢ Q).card ≤ M*W
    simpa [card_product] using Nat.mul_le_mul_left M hQcard
  have hQsum : (∑ q ∈ Q, (q:ℝ)⁻¹) ≤ 1+T := by
    rw [show Q = insert 1 W.primesLE from rfl, sum_insert (by simp [Nat.mem_primesLE])]
    simpa using add_le_add_left hT (1:ℝ)
  have hH : (∑ m ∈ Icc 1 M, (m:ℝ)⁻¹) ≤ 1+log M := by
    rw [← harmonic_real]
    exact harmonic_le_one_add_log M
  have hcard : (((cofactors M W).biUnion fun c => linearValues P Y (c.1*c.2)).card : ℝ) ≤
      ∑ c ∈ C, ((linearValues P Y (c.1*c.2)).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le :
      (C.biUnion fun c => linearValues P Y (c.1*c.2)).card ≤ _)
  refine hcard.trans ((Finset.sum_le_sum each).trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have he : (∑ c ∈ C, ((c.1:ℝ)⁻¹*(c.2:ℝ)⁻¹)) =
      (∑ m ∈ Icc 1 M, (m:ℝ)⁻¹)*(∑ q ∈ Q, (q:ℝ)⁻¹) := by
    change (∑ c ∈ Icc 1 M ×ˢ Q, ((c.1:ℝ)⁻¹*(c.2:ℝ)⁻¹)) = _
    simp [Finset.sum_product, ← Finset.mul_sum, Finset.sum_mul]
  rw [he]
  unfold rate E
  have hc' : (C.card:ℝ) ≤ (M:ℝ)*W := by exact_mod_cast hc
  have H : (C.card:ℝ)*(2*(P:ℝ)^(4*r)) ≤ 2*(M:ℝ)*W*(P:ℝ)^(4*r) := by
    nlinarith only [mul_le_mul_of_nonneg_right hc' (show (0:ℝ) ≤ 2*(P:ℝ)^(4*r) by positivity)]
  refine add_le_add ?_ H
  rw [mul_assoc (4*(Y:ℝ)*densityRate P M r S)]
  gcongr

end Pollack824


/- Count successor products by summing reciprocal weights over possible prime exponents. -/

open Finset Filter Real
open scoped BigOperators

namespace Pollack824

def successorProduct {A : Finset ℕ} {k : ℕ} (f : Fin k → A) : ℕ :=
  ∏ i, ((f i).val+1)

theorem successorProduct_pos {A : Finset ℕ} {k : ℕ} (f : Fin k → A) :
    0 < successorProduct f := Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem geom_weight_le (z L p : ℕ) :
    (∑ i : Fin (L+1), weight z p ^ i.val) ≤
      (if p ≤ 2*z then ((L:ℝ)+1) else 1) * exp (2*(z:ℝ)/p) := by
  by_cases hp : p ≤ 2*z
  · simp [weight, Nat.not_lt_of_ge hp, hp]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  · have h := Nat.lt_of_not_ge hp
    rw [if_neg hp, one_mul]
    simp only [weight, h, if_true]
    let w := (z:ℝ)/p
    have hw : 0 ≤ w := by positivity
    have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hpw : w ≤ 1/2 := by
      apply (div_le_iff₀ hp').mpr
      have hh : (2:ℝ)*z ≤ p := by exact_mod_cast h.le
      linarith
    have hden : 0 < 1-w := by linarith
    refine (geom_cap w hw (by linarith) _).trans ?_
    calc
      _ ≤ 1+2*w := by
        apply (inv_le_iff_one_le_mul₀ hden).mpr
        nlinarith only [mul_nonneg hw (show 0 ≤ 1-2*w by linarith)]
      _ ≤ exp (2*w) := by simpa [add_comm] using Real.add_one_le_exp (2*w)
      _ = _ := by congr 1; dsimp [w]; ring

theorem weight_sum_range (Y z L : ℕ) (_Y0 : 1 ≤ Y) :
    (∏ p ∈ (Y+1).primesLE, ∑ i : Fin (L+1), weight z p ^ i.val) ≤
      ((L:ℝ)+1)^(2*z) * exp (2*(z:ℝ)*(1+log ((Y:ℝ)+1))) := by
  classical
  let P := (Y+1).primesLE
  let Q := P.filter fun p => p ≤ 2*z
  have hQ : Q.card ≤ 2*z := by
    have hs : Q ⊆ Icc 1 (2*z) := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos, (mem_filter.mp hp).2⟩
    simpa using Finset.card_le_card hs
  have hS : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ 1+log ((Y:ℝ)+1) := by
    have hs : P ⊆ Icc 1 (Y+1) := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, (Nat.mem_primesLE.mp hp).1⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans ?_
    rw [← harmonic_real]
    simpa [Nat.cast_add] using harmonic_le_one_add_log (Y+1)
  calc
    _ ≤ ∏ p ∈ P, (if p ≤ 2*z then (L:ℝ)+1 else 1)*exp (2*(z:ℝ)/p) :=
      Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun i _ => pow_nonneg (weight_nonneg z p) _)
        (fun p _ => geom_weight_le z L p)
    _ = ((L:ℝ)+1)^Q.card * exp (2*(z:ℝ)*(∑ p ∈ P, (p:ℝ)⁻¹)) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      simp [Q, ← Finset.prod_filter, Finset.mul_sum, div_eq_mul_inv]
    _ ≤ _ := by
      apply mul_le_mul (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) hQ)
        (Real.exp_le_exp.mpr (by gcongr)) (by positivity) (by positivity)

theorem successor_image (A : Finset ℕ) (Y z k L : ℕ)
    (hY : 1 ≤ Y) (hz : 1 ≤ z) (hA : ∀ p ∈ A, p ≤ Y ∧ retained z p)
    (hL : (Y+1)^k ≤ 2^L) :
    (((univ : Finset (Fin k → A)).image successorProduct).card : ℝ) ≤
      (((Y:ℝ)+1)/(z:ℝ)^3)^k *
        (((L:ℝ)+1)^(2*z) * exp (2*(z:ℝ)*(1+log ((Y:ℝ)+1)))) := by
  classical
  let U := (univ : Finset (Fin k → A)).image successorProduct
  let P := (Y+1).primesLE
  let low : ℝ := (z:ℝ)^3 / ((Y:ℝ)+1)
  have hlow : 0 < low := by dsimp [low]; positivity
  have hpart (p : ℕ) (hp : p ∈ A) : low ≤ primeWeight (weight z) (p+1) := by
    refine (le_trans ?_ (retained_weight hz (hA p hp).2))
    dsimp [low]
    have h := (hA p hp).1
    gcongr
  have h1 (v : ℕ) (hv : v ∈ U) : low^k ≤ primeWeight (weight z) v := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    rw [successorProduct, primeWeight_prod _ _ _ (fun i _ => Nat.succ_ne_zero _)]
    simpa using Finset.prod_le_prod (s := univ) (f := fun _ : Fin k => low)
      (fun i _ => hlow.le) (fun i _ => hpart (f i) (f i).2)
  have h2 (v : ℕ) (hv : v ∈ U) : v ≠ 0 ∧ v.primeFactors ⊆ P ∧ ∀ p ∈ P, v.factorization p ≤ L := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    refine ⟨(successorProduct_pos f).ne', ?_, ?_⟩
    · intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨i,_,hid⟩ := (pp.prime.dvd_finsetProd_iff (fun i : Fin k => (f i).val+1)).mp
        (Nat.dvd_of_mem_primeFactors hp)
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.succ_pos _) hid).trans
        (Nat.succ_le_succ (hA (f i) (f i).2).1), pp⟩
    · intro p hp
      apply Nat.factorization_le_of_le_pow
      have hval : successorProduct f ≤ (Y+1)^k := by
        simpa [successorProduct] using Finset.prod_le_prod' (s := univ)
          (g := fun _ : Fin k => Y+1) (fun i _ => Nat.succ_le_succ (hA (f i) (f i).2).1)
      exact hval.trans (hL.trans (Nat.pow_le_pow_left (Nat.prime_of_mem_primesLE hp).two_le _))
  have hc : (U.card : ℝ)*low^k ≤ ∑ v ∈ U, primeWeight (weight z) v := by
    simpa using Finset.sum_le_sum h1
  have hh := hc.trans ((sum_weight_le_product (weight z) (weight_nonneg z) P U L h2).trans
    (weight_sum_range Y z L hY))
  have hl : low⁻¹ = ((Y:ℝ)+1)/(z:ℝ)^3 := by
    simp [low, div_eq_mul_inv, mul_inv_rev, mul_comm]
  calc (U.card:ℝ) ≤ _ / low^k := (le_div_iff₀ (pow_pos hlow k)).mpr hh
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow, hl, mul_comm]

noncomputable def positiveUnit (v : ℕ) : ℚˣ :=
  if h : v ≠ 0 then Units.mk0 (v:ℚ) (by exact_mod_cast h) else 1

noncomputable def successorUnit {A : Finset ℕ} (p : A) : ℚˣ :=
  positiveUnit (p.val+1)

theorem coe_positiveUnit {n : ℕ} (hn : n ≠ 0) :
    (positiveUnit n : ℚ) = n := by simp [positiveUnit, hn]

theorem tupleProd_successor {A : Finset ℕ} {k : ℕ} (f : Fin k → A) :
    tupleProd successorUnit f = positiveUnit (successorProduct f) := by
  apply Units.ext
  rw [coe_positiveUnit (successorProduct_pos f).ne']
  simp [tupleProd, successorUnit, coe_positiveUnit (Nat.succ_ne_zero _), successorProduct]

theorem successorUnit_image {A : Finset ℕ} (k : ℕ) :
    ((univ : Finset (Fin k → A)).image (tupleProd successorUnit)).card ≤
      ((univ : Finset (Fin k → A)).image successorProduct).card := by
  classical
  have he : ((univ : Finset (Fin k → A)).image (tupleProd successorUnit)) =
      (((univ : Finset (Fin k → A)).image successorProduct).image positiveUnit) := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun f _ => tupleProd_successor f)
  rw [he]
  exact Finset.card_image_le

theorem successor_energy {A : Finset ℕ} (k : ℕ) {R : ℝ} (hR : 0 < R)
    (h : (((univ : Finset (Fin k → A)).image successorProduct).card : ℝ) ≤ R^k) :
    ((A.card:ℝ)^2 / R)^k ≤ (energy (successorUnit (A:=A)) k : ℝ) := by
  classical
  have h₁ := energy_lower (successorUnit (A:=A)) k
  have hh : (A.card:ℝ)^(2*k) ≤
      (((univ : Finset (Fin k → A)).image (tupleProd successorUnit)).card:ℝ) *
      (energy (successorUnit (A:=A)) k : ℝ) := by
    exact_mod_cast (show _ from by simpa only [Fintype.card_coe] using h₁)
  have hi : (((univ : Finset (Fin k → A)).image (tupleProd successorUnit)).card : ℝ) ≤ R^k := by
    refine le_trans ?_ h
    exact_mod_cast successorUnit_image (A:=A) k
  have hf := hh.trans (mul_le_mul_of_nonneg_right hi (by positivity))
  rw [div_pow, ← pow_mul]
  exact (div_le_iff₀ (pow_pos hR k)).mpr (by simpa [Nat.mul_comm, mul_comm] using hf)

end Pollack824


/- Transfer repeat-free sequence collisions to the unweighted Erdos count. -/

open Finset Filter
open scoped BigOperators ArithmeticFunction.sigma

namespace Pollack824

def tupleValue {A : Finset ℕ} {k : ℕ} (f : Fin k → A) : ℕ := ∏ i, (f i).val

theorem tupleValue_lower {A : Finset ℕ} {k : ℕ} (f : Fin k → A)
    (hP : ∀ p ∈ A, Nat.Prime p) : 2^k ≤ tupleValue f := by
  simpa [tupleValue] using Finset.prod_le_prod' (s := univ) (f := fun _ : Fin k => 2)
    (g := fun i => (f i).val) (fun i _ => (hP _ (f i).2).two_le)

theorem tupleValue_upper {A : Finset ℕ} {k : ℕ} (f : Fin k → A)
    (Y : ℕ) (hY : ∀ p ∈ A, p ≤ Y) : tupleValue f ≤ Y^k := by
  simpa [tupleValue] using Finset.prod_le_prod' (s := univ) (g := fun _ : Fin k => Y)
    (fun i _ => hY (f i) (f i).2)

theorem tupleValue_factors {A : Finset ℕ} {k : ℕ} {f : Fin k → A}
    (hf : Function.Injective f) (hP : ∀ p ∈ A, Nat.Prime p) :
    (tupleValue f).primeFactors = univ.image (fun i => (f i).val) := by
  classical
  have hi : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp hf
  have hS : tupleValue f = ∏ p ∈ univ.image (fun i => (f i).val), p :=
    (Finset.prod_image (f := id) hi.injOn).symm
  rw [hS]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact hP _ (f i).2

theorem tupleValue_factors_card {A : Finset ℕ} {k : ℕ} {f : Fin k → A}
    (hf : Function.Injective f) (hP : ∀ p ∈ A, Nat.Prime p) :
    (tupleValue f).primeFactors.card = k := by
  have hi : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp hf
  rw [tupleValue_factors hf hP, Finset.card_image_of_injective _ hi]
  simp

theorem tupleValue_sigma {A : Finset ℕ} {k : ℕ} {f : Fin k → A}
    (hf : Function.Injective f) (hP : ∀ p ∈ A, Nat.Prime p) :
    σ 1 (tupleValue f) = successorProduct f := by
  classical
  have hi : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp hf
  let S := (univ : Finset (Fin k)).image fun i => (f i).val
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hP _ (f i).2
  have hS : tupleValue f = ∏ p ∈ S, p := (Finset.prod_image (f := id) hi.injOn).symm
  rw [hS, ArithmeticFunction.isMultiplicative_sigma.map_prod_of_prime S hp, successorProduct,
    ← Finset.prod_image (f := fun p => p+1) hi.injOn]
  apply Finset.prod_congr rfl
  intro p hp'
  simpa [Finset.sum_range_succ, add_comm] using
    ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (hp p hp')

theorem tupleValue_coprime {A : Finset ℕ} {k : ℕ} {f g : Fin k → A}
    (h : Function.Injective (Sum.elim f g)) (hP : ∀ p ∈ A, Nat.Prime p) :
    (tupleValue f).Coprime (tupleValue g) := by
  apply Nat.Coprime.prod_left
  intro i _
  apply Nat.Coprime.prod_right
  intro j _
  apply (Nat.coprime_primes (hP _ (f i).2) (hP _ (g j).2)).mpr
  intro e
  have he : Sum.inl i = Sum.inr j := h (Subtype.ext e)
  cases he

theorem left_inj_of_sum {A : Type*} {k : ℕ} {f g : Fin k → A}
    (h : Function.Injective (Sum.elim f g)) : Function.Injective f := fun _ _ e =>
  Sum.inl.inj (h (by simpa using e))

theorem right_inj_of_sum {A : Type*} {k : ℕ} {f g : Fin k → A}
    (h : Function.Injective (Sum.elim f g)) : Function.Injective g := fun _ _ e =>
  Sum.inr.inj (h (by simpa using e))

def validPairs (x : ℕ) : Finset (ℕ×ℕ) :=
  (Ico 1 x ×ˢ Ico 1 x).filter fun z =>
    z.1 < z.2 ∧ z.1.Coprime z.2 ∧ σ 1 z.1 = σ 1 z.2

theorem good_tuples_bound (A : Finset ℕ) (Y k x : ℕ) (hk : 0 < k)
    (hP : ∀ p ∈ A, Nat.Prime p) (hY : ∀ p ∈ A, p ≤ Y) (hx : Y^k < x) :
    (distinctCollisions (successorUnit (A:=A)) k).card ≤ 2*k^(2*k)*Erdos824.h x := by
  classical
  let S := distinctCollisions (successorUnit (A:=A)) k
  let w := validPairs x
  let F (z : (Fin k → A) × (Fin k → A)) : ℕ×ℕ :=
    (min (tupleValue z.1) (tupleValue z.2), max (tupleValue z.1) (tupleValue z.2))
  have hf (z : (Fin k → A) × (Fin k → A)) (hz : z ∈ S) :
      Function.Injective (Sum.elim z.1 z.2) := (mem_filter.mp hz).2
  have H (z : (Fin k → A) × (Fin k → A)) (hz : z ∈ S) : F z ∈ w := by
    rcases z with ⟨f,g⟩
    have hh := hf _ hz
    have hfg := tupleValue_coprime hh hP
    have hp (a : Fin k → A) : 1 < tupleValue a :=
      (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne').trans_le (tupleValue_lower a hP)
    have hm (a : Fin k → A) : tupleValue a ∈ Ico 1 x :=
      mem_Ico.mpr ⟨(hp a).le, (tupleValue_upper a Y hY).trans_lt hx⟩
    have hn : tupleValue f ≠ tupleValue g := by
      intro he
      have hc : tupleValue g = 1 := by simpa [he] using hfg
      exact (hp g).ne' hc
    have he : successorProduct f = successorProduct g := by
      have hh := (can_match _ _ _).mp (mem_filter.mp hz).1
      change tupleProd successorUnit f = tupleProd successorUnit g at hh
      rw [tupleProd_successor, tupleProd_successor] at hh
      have he := congrArg (fun v : ℚˣ => (v:ℚ)) hh
      rw [coe_positiveUnit (successorProduct_pos f).ne',
        coe_positiveUnit (successorProduct_pos g).ne'] at he
      exact_mod_cast he
    have Hσ := (tupleValue_sigma (left_inj_of_sum hh) hP).trans
      (he.trans (tupleValue_sigma (right_inj_of_sum hh) hP).symm)
    rcases lt_or_gt_of_ne hn with hl|hg
    · have hF : F (f,g) = (tupleValue f, tupleValue g) := by simp [F, min_eq_left hl.le, max_eq_right hl.le]
      rw [hF]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm f,hm g⟩,hl,hfg,Hσ⟩
    · have hF : F (f,g) = (tupleValue g, tupleValue f) := by simp [F, min_eq_right hg.le, max_eq_left hg.le]
      rw [hF]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm g,hm f⟩,hg,hfg.symm,Hσ.symm⟩
  change S.card ≤ 2*k^(2*k)*w.card
  apply Finset.card_le_mul_card_image_of_maps_to H (2*k^(2*k))
  intro v hv
  let T := S.filter fun z => F z = v
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with hT|hT
  · simp [hT]
  obtain ⟨z,hz⟩ := hT
  have hvp : v.1.primeFactors.card = k ∧ v.2.primeFactors.card = k := by
    obtain ⟨hzS,hzv⟩ := mem_filter.mp hz
    have hi := hf z hzS
    have h1 := tupleValue_factors_card (left_inj_of_sum hi) hP
    have h2 := tupleValue_factors_card (right_inj_of_sum hi) hP
    rw [← hzv]
    rcases le_total (tupleValue z.1) (tupleValue z.2) with h|h
    · exact ⟨by simpa [F, min_eq_left h] using h1, by simpa [F,max_eq_right h] using h2⟩
    · exact ⟨by simpa [F, min_eq_right h] using h2, by simpa [F,max_eq_left h] using h1⟩
  have fibre (a b : ℕ) (ha : a.primeFactors.card = k) (hb : b.primeFactors.card = k) :
      (S.filter fun z => tupleValue z.1 = a ∧ tupleValue z.2 = b).card ≤ k^(2*k) := by
    let V := S.filter fun z => tupleValue z.1 = a ∧ tupleValue z.2 = b
    have map1 (z : V) (i : Fin k) : (z.val.1 i).val ∈ a.primeFactors := by
      obtain ⟨hS,hval⟩ := mem_filter.mp z.2
      rw [← hval.1, tupleValue_factors (left_inj_of_sum (hf _ hS)) hP]
      exact mem_image_of_mem _ (mem_univ _)
    have map2 (z : V) (i : Fin k) : (z.val.2 i).val ∈ b.primeFactors := by
      obtain ⟨hS,hval⟩ := mem_filter.mp z.2
      rw [← hval.2, tupleValue_factors (right_inj_of_sum (hf _ hS)) hP]
      exact mem_image_of_mem _ (mem_univ _)
    let f (z : V) : (Fin k → a.primeFactors) × (Fin k → b.primeFactors) :=
      (fun i => ⟨(z.val.1 i).val,map1 z i⟩,fun i => ⟨(z.val.2 i).val,map2 z i⟩)
    have hfi : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      apply Prod.ext
      · funext i
        exact Subtype.ext (congrArg (fun v : a.primeFactors => (v:ℕ)) (congrFun (congrArg Prod.fst he) i))
      · funext i
        exact Subtype.ext (congrArg (fun v : b.primeFactors => (v:ℕ)) (congrFun (congrArg Prod.snd he) i))
    have hh := Fintype.card_le_of_injective f hfi
    rw [Fintype.card_coe V] at hh
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Nat.mul_comm 2, pow_mul, pow_two, ha, hb] using hh
  have hcov : T ⊆ (S.filter fun z => tupleValue z.1 = v.1 ∧ tupleValue z.2 = v.2) ∪
      (S.filter fun z => tupleValue z.1 = v.2 ∧ tupleValue z.2 = v.1) := by
    intro z hz
    obtain ⟨hzS,hzv⟩ := mem_filter.mp hz
    rcases le_total (tupleValue z.1) (tupleValue z.2) with h|h
    · have hh : (tupleValue z.1,tupleValue z.2) = v := by simpa [F,min_eq_left h,max_eq_right h] using hzv
      exact mem_union_left _ (mem_filter.mpr ⟨hzS,congrArg Prod.fst hh,congrArg Prod.snd hh⟩)
    · have hh : (tupleValue z.2,tupleValue z.1) = v := by simpa [F,min_eq_right h,max_eq_left h] using hzv
      exact mem_union_right _ (mem_filter.mpr ⟨hzS,congrArg Prod.snd hh,congrArg Prod.fst hh⟩)
  refine (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans ?_)
  have h := Nat.add_le_add (fibre _ _ hvp.1 hvp.2) (fibre _ _ hvp.2 hvp.1)
  omega

end Pollack824


/- Two elementary eventual estimates for the parameter choices. -/

open Finset Filter Real
open scoped BigOperators Topology

namespace Pollack824

theorem poly_le_two_pow (d : ℕ) (C : ℝ) :
    ∀ᶠ u : ℕ in atTop, C*(u:ℝ)^d ≤ (2:ℝ)^u := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).const_mul C
  simp only [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu
  change C*((u:ℝ)^d*(1/2:ℝ)^u) < 1 at hu
  rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv] at hu
  exact ((div_lt_iff₀ (by positivity)).mp (show C*(u:ℝ)^d / 2^u < 1 from hu)).le.trans_eq (one_mul _)

theorem log_poly_le_linear (d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ u : ℕ in atTop, C*(1+log (u:ℝ))^d ≤ u := by
  have ht : Tendsto (fun x : ℝ => log x ^ d / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero
  have h := ((ht.comp tendsto_natCast_atTop_atTop).const_mul (C*2^d))
  simp only [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with u hu hlog h1
  change 1 ≤ log (u:ℝ) at hlog
  change (C*2^d)*(log (u:ℝ)^d / (u:ℝ)) < 1 at hu
  rw [← mul_div_assoc] at hu
  have hU : (0:ℝ) < u := by exact_mod_cast h1
  have hn := ((div_lt_iff₀ hU).mp hu).le.trans_eq (one_mul _)
  calc
    _ ≤ C*(2*log (u:ℝ))^d := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC
    _ = (C*2^d)*(log (u:ℝ)^d) := by rw [mul_pow]; ring
    _ ≤ _ := hn

theorem log_two_lb : (1/2:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
theorem log_two_ub : log (2:ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]

def atomLimit (u : ℕ) : ℕ := 2^(u^5)
def sieveLimit (u : ℕ) : ℕ := 2^(u^3)
def weightLimit (u : ℕ) : ℕ := u^100
def secondLimit (u : ℕ) : ℕ := 2^(3*u^5/4)

noncomputable def reciprocalLimit (u : ℕ) : ℝ := 5 + 20*log (u:ℝ)

theorem two_pow_cast (a : ℕ) : ((2^a : ℕ) : ℝ) = (2:ℝ)^a := by simp

theorem log_atomLimit (u : ℕ) : log (atomLimit u : ℝ) = (u:ℝ)^5 * log 2 := by
  rw [atomLimit, two_pow_cast, log_pow]
  push_cast
  rfl

theorem log_atomLimit_succ (u : ℕ) :
    log ((atomLimit u : ℝ)+1) ≤ ((u:ℝ)^5+1)*log 2 := by
  have hy : (1:ℝ) ≤ atomLimit u := by unfold atomLimit; exact_mod_cast Nat.one_le_two_pow
  calc
    _ ≤ log (2*(atomLimit u : ℝ)) := Real.log_le_log (by positivity) (by linarith)
    _ = _ := by rw [log_mul (by norm_num) (by positivity), log_atomLimit]; ring

end Pollack824


/- An eventual prime supply from the upper sieve and Chebyshev's bound. -/

open Finset Filter Real
open scoped BigOperators Topology

namespace Pollack824

theorem density_small :
    ∀ᶠ u : ℕ in atTop,
      4*densityRate (sieveLimit u) ((weightLimit u)^3) u (reciprocalLimit u) *
        (1 + log (((weightLimit u)^3 : ℕ):ℝ)) * (1+reciprocalLimit u) ≤
          1/(8*(u:ℝ)^5) := by
  let C : ℝ := 16*4*301*26*(4*(302:ℝ)^2)^2
  filter_upwards [log_poly_le_linear 6 (C:=C) (by dsimp [C]; positivity),
    log_poly_le_linear 1 (C := 302) (by norm_num),
    poly_le_two_pow 7 64, eventually_ge_atTop 2] with u hpoly hlin htwo hu
  let M := (weightLimit u)^3
  let P := sieveLimit u
  let S := reciprocalLimit u
  let U := 1 + log (u:ℝ)
  let T := 2*(1+log (2*(M:ℝ)))^2 / log (P:ℝ)
  have hu₀ : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hup := zero_lt_one.trans_le hu₀
  have hlog₀ : 0 ≤ log (u:ℝ) := Real.log_nonneg hu₀
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hM : log (M:ℝ) = 300*log (u:ℝ) := by
    rw [show (M:ℝ) = ((u:ℝ)^100)^3 by simp [M,weightLimit], ← pow_mul, Real.log_pow]
    norm_num
  have hMM : log (2*(M:ℝ)) = log 2 + 300*log (u:ℝ) := by
    rw [Real.log_mul (by norm_num) (by dsimp [M,weightLimit]; positivity), hM]
  have h1 : 0 ≤ 1+log (2*(M:ℝ)) := by rw [hMM]; linarith [log_two_lb]
  have h2 : 1+log (2*(M:ℝ)) ≤ 302*U := by rw [hMM]; dsimp [U]; linarith [log_two_ub]
  have h3 : 0 ≤ 1+log (M:ℝ) := by rw [hM]; linarith
  have h4 : 1+log (M:ℝ) ≤ 301*U := by rw [hM]; dsimp [U]; linarith
  have h5 : 0 ≤ 1+S := by dsimp [S,reciprocalLimit]; linarith
  have h6 : 1+S ≤ 26*U := by dsimp [S,reciprocalLimit,U]; linarith
  have hP : log (P:ℝ) = (u:ℝ)^3*log 2 := by
    rw [show P=sieveLimit u from rfl, sieveLimit, two_pow_cast, log_pow]
    push_cast
    rfl
  have hP₁ : (u:ℝ)^3/2 ≤ log (P:ℝ) := by
    rw [hP, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left (by simpa using log_two_lb) (by positivity)
  have hP₀ : 0 < log (P:ℝ) := (by positivity : 0 < (u:ℝ)^3/2).trans_le hP₁
  have hb : T ≤ (4*(302:ℝ)^2)*U^2/(u:ℝ)^3 := by
    have hpow := pow_le_pow_left₀ h1 h2 2
    unfold T
    calc
      _ ≤ 2*(302*U)^2 / ((u:ℝ)^3/2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity) hP₁
      _ = _ := by ring
  have hmain : 4*T^2*(1+log (M:ℝ))*(1+S) ≤ 1/(16*(u:ℝ)^5) := by
    calc
      _ ≤ 4*((4*(302:ℝ)^2)*U^2/(u:ℝ)^3)^2*(301*U)*(26*U) := by
        have ht : 0 ≤ T := div_nonneg (by positivity) hP₀.le
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ht hb _) (by norm_num)) h4 h3 (by positivity)) h6 h5 (by positivity)
      _ = C*U^6 / (16*(u:ℝ)^6) := by dsimp [C]; ring
      _ ≤ _ := by
        have h : C*U^6 ≤ (u:ℝ) := hpoly
        have hden : (0:ℝ) < 16*(u:ℝ)^6 := by positivity
        refine (div_le_div_of_nonneg_right h hden.le).trans_eq ?_
        field_simp [hup.ne']
  have hlin' : (302:ℝ)*U ≤ u := by simpa [U] using hlin
  have hS : 4*S ≤ (u:ℝ)*log 2 := by
    have hle := mul_le_mul_of_nonneg_left log_two_lb (show (0:ℝ) ≤ u by positivity)
    dsimp [S,reciprocalLimit,U] at hlin' ⊢
    linarith
  have hexp : exp (4*S) ≤ (2:ℝ)^u := by
    refine (Real.exp_le_exp.mpr hS).trans_eq ?_
    rw [exp_nat_mul, exp_log (by norm_num)]
  have htail0 : (1/2:ℝ)^(2*u)*exp (4*S) ≤ ((2:ℝ)^u)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq ?_
    rw [one_div, mul_comm 2 u, pow_mul, inv_pow]
    have ht : (2:ℝ)^u ≠ 0 := by positivity
    field_simp [ht]
  have htail : 4*((1/2:ℝ)^(2*u)*exp (4*S))*(1+log (M:ℝ))*(1+S) ≤
      1/(16*(u:ℝ)^5) := by
    have hl : 1+log (M:ℝ) ≤ (u:ℝ) := h4.trans (by linarith)
    have hs : 1+S ≤ (u:ℝ) := h6.trans (by linarith)
    calc
      _ ≤ 4*((2:ℝ)^u)⁻¹*(u:ℝ)*(u:ℝ) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htail0 (by norm_num))
          hl h3 (by positivity)) hs h5 (by positivity)
      _ ≤ _ := by
        have h0 : (0:ℝ)<(2:ℝ)^u := by positivity
        have h1 : (0:ℝ)<16*(u:ℝ)^5 := by positivity
        rw [show 4*((2:ℝ)^u)⁻¹*(u:ℝ)*(u:ℝ) = 4*(u:ℝ)^2/(2:ℝ)^u by
          simp [div_eq_mul_inv]; ring]
        apply (div_le_div_iff₀ h0 h1).mpr
        calc
          _ = 64*(u:ℝ)^7 := by ring
          _ ≤ _ := by simpa only [one_mul] using htwo
  change 4*(T^2 + (1/2:ℝ)^(2*u)*exp (4*S))*(1+log (M:ℝ))*(1+S) ≤ _
  calc
    _ = 4*T^2*(1+log (M:ℝ))*(1+S) +
        4*((1/2:ℝ)^(2*u)*exp (4*S))*(1+log (M:ℝ))*(1+S) := by ring
    _ ≤ 1/(16*(u:ℝ)^5) + 1/(16*(u:ℝ)^5) := add_le_add hmain htail
    _ = _ := by ring

theorem weighted_supply :
    ∀ᶠ u : ℕ in atTop, ∃ A : Finset ℕ,
      (atomLimit u:ℝ)/(u:ℝ)^6 ≤ (A.card:ℝ) ∧
      ∀ p ∈ A, p.Prime ∧ p ≤ atomLimit u ∧ retained (weightLimit u) p := by
  filter_upwards [density_small, poly_le_two_pow 300 1, poly_le_two_pow 7 64,
    eventually_ge_atTop 64] with u hdens hm htwo hu
  let Y := atomLimit u
  let P := sieveLimit u
  let z := weightLimit u
  let M := z^3
  let w := 3*u^5/4
  let W := secondLimit u
  let S := reciprocalLimit u
  let A := Y.primesLE.filter (retained z)
  let E := exceptions Y z
  have hup : (0:ℝ)<u := by exact_mod_cast (show 0 < u by omega)
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hy : 1 ≤ Y := by dsimp [Y,atomLimit]; exact Nat.one_le_two_pow
  have hy' : 1 < Y := by dsimp [Y,atomLimit]; exact one_lt_pow₀ (by decide) (by positivity)
  have hp : 1 < P := by dsimp [P,sieveLimit]; exact one_lt_pow₀ (by decide) (by positivity)
  have hz : 1 ≤ z := by dsimp [z,weightLimit]; exact one_le_pow₀ (by omega)
  have hm₀ : 1 ≤ M := one_le_pow₀ hz
  have hm' : (M:ℝ) ≤ (2:ℝ)^u := by
    simpa [M,z,weightLimit,←pow_mul] using hm
  have hm'' : M ≤ 2^u := by exact_mod_cast hm'
  have hw : 1 ≤ W := by dsimp [W,secondLimit]; exact Nat.one_le_two_pow
  have hu4 : 32*u^4 ≤ u^5 := by rw [show u^5 = u^4*u from pow_succ u 4, mul_comm (u^4) u]; exact Nat.mul_le_mul_right _ (by omega)
  have hu3 : u^3 ≤ u^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hu1' : u ≤ u^4 := Nat.le_self_pow (by decide : 4 ≠ 0) u
  have hW2 : Y+1 ≤ W^2 := by
    have ha : u^5+1 ≤ 2*w := by dsimp only [w]; omega
    have hY : Y+1 ≤ 2^(u^5+1) := by rw [pow_succ]; change Y+1≤Y*2; omega
    refine hY.trans ?_
    dsimp only [W,secondLimit]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hMW : M*W ≤ Y+1 := by
    calc
      _ ≤ (2:ℕ)^u*2^w := Nat.mul_le_mul_right W hm''
      _ = 2^(u+w) := (pow_add ..).symm
      _ ≤ Y := Nat.pow_le_pow_right (by decide) (by dsimp only [w]; omega)
      _ ≤ _ := by omega
  have hrec {J : ℕ} (hJ : J ≤ 2^(u^5+1)) :
      (∑ p ∈ J.primesLE, (p:ℝ)⁻¹) ≤ S := by
    have h := primeRecip_le_log hJ
    push_cast at h
    rw [Real.log_pow] at h
    rw [show S = 5+4*(5*log (u:ℝ)) by dsimp [S,reciprocalLimit]; ring]
    exact h
  have hrecP := hrec (show P ≤ 2^(u^5+1) from Nat.pow_le_pow_right (by decide) (by omega))
  have hrecW := hrec (show W ≤ 2^(u^5+1) from Nat.pow_le_pow_right (by decide) (by omega))
  have hcover := (Finset.card_le_card (exception_cover P Y z W hp.le hW2)).trans
    (Finset.card_union_le _ _)
  have hcover' : (E.card:ℝ) ≤ ((M:ℝ)*(P:ℝ)^2+1) +
      (((cofactors M W).biUnion fun c => linearValues P Y (c.1*c.2)).card : ℝ) := by
    rw [card_range] at hcover
    exact_mod_cast hcover
  have hpattern := bound_pattern_union P Y M W u hp hw hm₀ hy hMW S S hrecP hrecW
  let V := (2:ℝ)^(u^5-u)
  have hV : V*2^u = (Y:ℝ) := by
    rw [← pow_add, Nat.sub_add_cancel (hu1'.trans (by omega))]
    exact (two_pow_cast (u^5)).symm
  have hv₁ : (1:ℝ) ≤ V := one_le_pow₀ (by norm_num)
  have hMP : (M:ℝ)*(P:ℝ)^2 ≤ V := by
    refine (mul_le_mul_of_nonneg_right hm' (show 0≤(P:ℝ)^2 by positivity)).trans ?_
    rw [show (P:ℝ) = 2^(u^3) by simp [P,sieveLimit], ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hMWP : (M:ℝ)*(W:ℝ)*(P:ℝ)^(4*u) ≤ V := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm'
      (show (0:ℝ)≤W by positivity)) (show (0:ℝ)≤(P:ℝ)^(4*u) by positivity)).trans ?_
    rw [show (P:ℝ) = 2^(u^3) by simp [P,sieveLimit], show (W:ℝ) = 2^w by simp [W,secondLimit,w],
      ← pow_mul, ← pow_add, ← pow_add]
    have he : u^3*(4*u) = 4*u^4 := by ring
    rw [he]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp only [w]; omega)
  have hsig : 4*V ≤ (Y:ℝ)/(8*(u:ℝ)^5) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hsmall : 32*(u:ℝ)^5 ≤ (2:ℝ)^u := by
      refine (le_trans ?_ htwo)
      have hp : (u:ℝ)^5 ≤ (u:ℝ)^7 := pow_le_pow_right₀ hu1 (by decide)
      nlinarith only [hp, pow_nonneg hup.le 5]
    rw [← hV]
    calc
      _ = V*(32*(u:ℝ)^5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  have hexc : (E.card:ℝ) ≤ (Y:ℝ)/(4*(u:ℝ)^5) := by
    have main : 4*(Y:ℝ)*densityRate P M u S*(1+log (M:ℝ))*(1+S) ≤ (Y:ℝ)/(8*(u:ℝ)^5) := by
      calc
        _ = (Y:ℝ)*(4*densityRate P M u S*(1+log (M:ℝ))*(1+S)) := by ring
        _ ≤ (Y:ℝ)*(1/(8*(u:ℝ)^5)) := mul_le_mul_of_nonneg_left hdens (by positivity)
        _ = _ := by ring
    have err : (M:ℝ)*(P:ℝ)^2+1+2*(M:ℝ)*W*(P:ℝ)^(4*u) ≤ 4*V := by
      nlinarith only [hMP, hMWP, hv₁]
    have hhalf : (Y:ℝ)/(8*(u:ℝ)^5)+(Y:ℝ)/(8*(u:ℝ)^5) = (Y:ℝ)/(4*(u:ℝ)^5) := by ring
    rw [← hhalf]
    linarith only [hcover',hpattern,main,err,hsig]
  have hπ : (Y:ℝ)/(2*(u:ℝ)^5) ≤ (Y.primesLE.card:ℝ) := by
    have hj := Chebyshev.pi_ge Y
    rw [← Nat.primesLE_card_eq_primeCounting] at hj
    have hden : 0 < log (Y:ℝ) := Real.log_pos (by exact_mod_cast hy')
    have h₀ := (div_le_iff₀ hden).mp hj
    have h₁ := log_atomLimit_succ u
    change log ((Y:ℝ)+1) ≤ _ at h₁
    have h₂ : ((u:ℝ)^5+1) ≤ (Y:ℝ)/2 := by
      have hY : (2:ℝ)^u ≤ (Y:ℝ) := by
        rw [show (Y:ℝ) = 2^(u^5) by simp [Y,atomLimit]]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hh : (u:ℝ)^5 ≤ (u:ℝ)^7 := pow_le_pow_right₀ hu1 (by decide)
      have hh' : (1:ℝ) ≤ (u:ℝ)^5 := one_le_pow₀ hu1
      nlinarith only [hY,hh,hh',htwo]
    have h₃ : (Y:ℝ)/2*log 2 ≤ ((Y.primesLE.card:ℝ)*(u:ℝ)^5)*log 2 := by
      have h := mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
      rw [show log (Y:ℝ) = (u:ℝ)^5 * log 2 from log_atomLimit u] at h₀
      nlinarith only [h₀,h₁,h]
    apply (div_le_iff₀ (by positivity)).mpr
    have hf := le_of_mul_le_mul_right h₃ (Real.log_pos (by norm_num : (1:ℝ)<2))
    linarith only [hf]
  have hpart : (A.card:ℝ) + (E.card:ℝ) = (Y.primesLE.card:ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Y.primesLE) (retained z))
  refine ⟨A, ?_, ?_⟩
  · have hA : (Y:ℝ)/(4*(u:ℝ)^5) ≤ (A.card:ℝ) := by
      have he : (Y:ℝ)/(2*(u:ℝ)^5) = 2*((Y:ℝ)/(4*(u:ℝ)^5)) := by ring
      rw [he] at hπ
      linarith only [hpart,hπ,hexc]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_).trans hA
    rw [pow_succ]
    have h4 : (4:ℝ)≤u := by exact_mod_cast (show 4 ≤ u by omega)
    exact mul_le_mul_of_nonneg_right h4 (by positivity) |>.trans_eq (mul_comm _ _)
  · intro p hp
    obtain ⟨hy,hz⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hy,Nat.le_of_mem_primesLE hy,hz⟩

end Pollack824


/- Choose a prime and tuple scale for each sufficiently large cutoff. -/

open Finset Filter Real
open scoped BigOperators Topology

namespace Pollack824

theorem successor_scale (u k : ℕ) (hu : 2 ≤ u)
    (hlo : u^119 ≤ k) (hhi : k ≤ u^121)
    (hexp : 3*(u:ℝ)^126 ≤ (2:ℝ)^u)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p ≤ atomLimit u ∧ retained (weightLimit u) p) :
    (((univ : Finset (Fin k → A)).image successorProduct).card : ℝ) ≤
      ((atomLimit u : ℝ)/(u:ℝ)^298)^k := by
  let Y := atomLimit u
  let z := weightLimit u
  let L := (u^5+1)*k
  let O : ℝ := ((L:ℝ)+1)^(2*z) * exp (2*(z:ℝ)*(1+log ((Y:ℝ)+1)))
  have hu₂ : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hu₁ : (1:ℝ) ≤ u := (by norm_num : (1:ℝ)≤2).trans hu₂
  have hu₀ : (0:ℝ)<u := zero_lt_one.trans_le hu₁
  have hY : (1:ℝ)≤Y := by dsimp [Y,atomLimit]; simp [one_le_pow₀]
  have hY' : 1 ≤ Y := by exact_mod_cast hY
  have hz : 1 ≤ z := by dsimp [z,weightLimit]; exact one_le_pow₀ (by omega)
  have hL : (Y+1)^k ≤ 2^L := by
    have h : Y+1 ≤ 2^(u^5+1) := by rw [pow_succ]; change Y+1≤Y*2; omega
    dsimp only [L]
    rw [pow_mul]
    exact Nat.pow_le_pow_left h k
  have hLreal : (L:ℝ)+1 ≤ 3*(u:ℝ)^126 := by
    have hku : (k:ℝ)≤(u:ℝ)^121 := by exact_mod_cast hhi
    have hup : (1:ℝ) ≤ (u:ℝ)^5 := one_le_pow₀ hu₁
    have h := mul_le_mul (show (u:ℝ)^5+1 ≤ 2*(u:ℝ)^5 by linarith)
      hku (by positivity) (by positivity)
    have hh : (L:ℝ) = ((u:ℝ)^5+1)*(k:ℝ) := by simp [L]
    rw [hh]
    have he : (2*(u:ℝ)^5)*(u:ℝ)^121 = 2*(u:ℝ)^126 := by ring
    rw [he] at h
    linarith only [h,one_le_pow₀ hu₁ (n:=126)]
  have hLl : log ((L:ℝ)+1) ≤ (u:ℝ)^6 := by
    have t := Real.log_le_log (by positivity : 0 < (L:ℝ)+1) (hLreal.trans hexp)
    rw [Real.log_pow] at t
    have h := mul_le_mul_of_nonneg_left log_two_ub (show (0:ℝ)≤u by positivity)
    have h' : (u:ℝ) ≤ (u:ℝ)^6 := by
      simpa using pow_le_pow_right₀ hu₁ (show 1 ≤ 6 by decide)
    linarith only [t,h,h']
  have hYl : log ((Y:ℝ)+1) ≤ (u:ℝ)^6 := by
    have t := log_atomLimit_succ u
    have hp : (1:ℝ) ≤ (u:ℝ)^5 := one_le_pow₀ hu₁
    have hh : 2*(u:ℝ)^5 ≤ (u:ℝ)^6 := by
      rw [show (u:ℝ)^6 = (u:ℝ)^5*u from pow_succ _ 5, mul_comm ((u:ℝ)^5) (u:ℝ)]
      exact mul_le_mul_of_nonneg_right hu₂ (by positivity)
    have h := mul_le_mul_of_nonneg_left log_two_ub (show 0 ≤ (u:ℝ)^5+1 by positivity)
    linarith only [t,h,hp,hh]
  have hO : O ≤ (2:ℝ)^k := by
    apply (Real.log_le_log_iff (by dsimp [O]; positivity) (by positivity)).mp
    have hlog := mul_le_mul_of_nonneg_left log_two_lb (show (0:ℝ)≤k by positivity)
    have hklo : (u:ℝ)^119 ≤ k := by exact_mod_cast hlo
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hu₂ 13
    have h' : (12:ℝ) ≤ (u:ℝ)^13 := (by norm_num : (12:ℝ) ≤ 2^13).trans h
    have h'' := mul_le_mul_of_nonneg_right h' (show 0≤(u:ℝ)^106 by positivity)
    have hhh : (u:ℝ)^13*(u:ℝ)^106 = (u:ℝ)^119 := by ring
    rw [hhh] at h''
    have h6 : (1:ℝ) ≤ (u:ℝ)^6 := one_le_pow₀ hu₁
    have hz' : (z:ℝ) = (u:ℝ)^100 := by simp [z,weightLimit]
    unfold O
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_pow]
    push_cast
    change 2*(z:ℝ)*log ((L:ℝ)+1) + 2*(z:ℝ)*(1+log ((Y:ℝ)+1)) ≤ (k:ℝ)*log 2
    calc
      _ = 2*(z:ℝ)*(log ((L:ℝ)+1)+1+log ((Y:ℝ)+1)) := by ring
      _ ≤ 2*(z:ℝ)*(3*(u:ℝ)^6) := mul_le_mul_of_nonneg_left (by linarith only [hLl,hYl,h6]) (by positivity)
      _ = 6*(u:ℝ)^106 := by rw [hz']; ring
      _ ≤ _ := by linarith only [hlog,hklo,h'']
  have hbase : (((Y:ℝ)+1)/(z:ℝ)^3)*2 ≤ (Y:ℝ)/(u:ℝ)^298 := by
    have hz' : (z:ℝ)^3 = (u:ℝ)^300 := by simp [z,weightLimit,←pow_mul]
    rw [div_mul_eq_mul_div, hz']
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have he : (u:ℝ)^300 = (u:ℝ)^298*(u:ℝ)^2 := by ring
    rw [he]
    have h₁ : (((Y:ℝ)+1)*2) ≤ (Y:ℝ)*(u:ℝ)^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hu₂ 2
      have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤Y by positivity)
      linarith only [hh,hY]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (show (0:ℝ)≤(u:ℝ)^298 by positivity)]
  have hw := successor_image A Y z k L hY' hz hA hL
  refine hw.trans ?_
  calc
    _ ≤ (((Y:ℝ)+1)/(z:ℝ)^3)^k * (2:ℝ)^k := mul_le_mul_of_nonneg_left hO (by positivity)
    _ = ((((Y:ℝ)+1)/(z:ℝ)^3)*2)^k := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _

theorem enough_pairs (u k x : ℕ) (hu : 2 ≤ u)
    (hlo : u^119 ≤ k) (hhi : k ≤ u^121) (hexp : 3*(u:ℝ)^126 ≤ (2:ℝ)^u)
    (hx : (atomLimit u)^k < x) (A : Finset ℕ)
    (hlarge : (atomLimit u:ℝ)/(u:ℝ)^6 ≤ A.card)
    (hall : ∀ p ∈ A, p.Prime ∧ p ≤ atomLimit u ∧ retained (weightLimit u) p) :
    (2*atomLimit u)^k ≤ 4*Erdos824.h x := by
  classical
  let Y := atomLimit u
  let n : ℝ := A.card
  let R := (Y:ℝ)/(u:ℝ)^298
  let B := n^2/R
  have hu₂ : (2:ℝ)≤u := by exact_mod_cast hu
  have hu₀ : (0:ℝ)<u := (by norm_num : (0:ℝ)<2).trans_le hu₂
  have hY : 0<Y := by dsimp [Y,atomLimit]; positivity
  have hR : 0<R := by unfold R; positivity
  have hn : 0<n := (by positivity : 0 < (Y:ℝ)/(u:ℝ)^6).trans_le hlarge
  have hn' : (0:ℝ) < (A.card:ℝ) := hn
  have hnn : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hn')
  have _ : Nonempty A := ⟨⟨hnn.choose, hnn.choose_spec⟩⟩
  have hB : 0 < B := by unfold B; positivity
  have hK : 2 ≤ k := (hu.trans (Nat.le_self_pow (by decide : 119 ≠ 0) u)).trans hlo
  have hk₀ : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hk₂ : (k:ℝ)^2 ≤ (u:ℝ)^242 := by
    rw [show (u:ℝ)^242 = ((u:ℝ)^121)^2 by rw [← pow_mul]]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hhi) _
  have cap := successor_scale u k hu hlo hhi hexp A (fun p hp => (hall p hp).2)
  have hE : B^k ≤ (energy (successorUnit (A:=A)) k:ℝ) := successor_energy k hR cap
  have hcomp : 8*(k:ℝ)^2*R ≤ n := by
    have h₀ : (8:ℝ) ≤ (u:ℝ)^50 :=
      (by norm_num : (8:ℝ)≤2^50).trans (pow_le_pow_left₀ (by norm_num) hu₂ _)
    calc
      _ ≤ 8*(u:ℝ)^242*R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk₂ (by norm_num)) hR.le
      _ = (8/(u:ℝ)^50)*((Y:ℝ)/(u:ℝ)^6) := by dsimp [R]; field_simp [hu₀.ne']
      _ ≤ _ := (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr h₀)).trans hlarge
  have hB' : 8*(k:ℝ)^2*n ≤ B := by
    apply (le_div_iff₀ hR).mpr
    calc
      _ = (8*(k:ℝ)^2*R)*n := by ring
      _ ≤ n*n := mul_le_mul_of_nonneg_right hcomp hn.le
      _ = n^2 := (pow_two _).symm
  have hBbig : (2*(Y:ℝ))*(k:ℝ)^2 ≤ B := by
    have H : (Y:ℝ)*(u:ℝ)^286 ≤ B := by
      apply (le_div_iff₀ hR).mpr
      calc
        _ = ((Y:ℝ)/(u:ℝ)^6)^2 := by dsimp [R]; field_simp [hu₀.ne']
        _ ≤ n^2 := pow_le_pow_left₀ (by positivity) hlarge _
    calc
      _ ≤ 2*(Y:ℝ)*(u:ℝ)^242 := mul_le_mul_of_nonneg_left hk₂ (by positivity)
      _ ≤ (Y:ℝ)*((u:ℝ)^44*(u:ℝ)^242) := by
        have h : (2:ℝ) ≤ (u:ℝ)^44 :=
          (by norm_num : (2:ℝ)≤2^44).trans (pow_le_pow_left₀ (by norm_num) hu₂ _)
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (show 0≤(Y:ℝ) by positivity))
          (show 0≤(u:ℝ)^242 by positivity)
        nlinarith only [hh]
      _ ≤ _ := by rw [← pow_add]; exact H
  obtain ⟨l,rfl⟩ := (show ∃ l, k = l+2 from ⟨k-2,by omega⟩)
  have hgood := distinct_lower (successorUnit (A:=A)) l hB hE
    (by simpa only [Fintype.card_coe, Nat.cast_add, Nat.cast_ofNat] using hB')
  have hpairs := good_tuples_bound A Y (l+2) x (by omega)
    (fun p hp => (hall p hp).1) (fun p hp => (hall p hp).2.1) hx
  have hpairs' : ((distinctCollisions (successorUnit (A:=A)) (l+2)).card:ℝ) ≤
      2*((l+2:ℕ):ℝ)^(2*(l+2))*Erdos824.h x := by exact_mod_cast hpairs
  have last : (2*(Y:ℝ))^(l+2) ≤ 4*(Erdos824.h x:ℝ) := by
    have h := (pow_le_pow_left₀ (by positivity) hBbig (l+2)).trans hE
    rw [mul_pow, ← pow_mul] at h
    apply le_of_mul_le_mul_right _ (pow_pos hk₀ (2*(l+2)))
    linarith only [h,hgood,hpairs']
  exact_mod_cast last

theorem tuple_scale (K u l : ℕ) (hu2p : (2:ℕ)^125 ≤ u) (huK : 4*K+4 ≤ u)
    (hlow : u^125 ≤ l) (hupper : l < (u+1)^125) :
    ∃ k : ℕ, u^119 ≤ k ∧ k ≤ u^121 ∧ u^5*k < l ∧
      l+1 ≤ u^5*k+(u^5+2) ∧ u^5+2+4*K ≤ k := by
  let k := (l-1)/(u^5)
  have hu : 2 ≤ u := (show (2:ℕ) ≤ 2^125 from by norm_num).trans hu2p
  have hu0 : 0 < u := Nat.zero_lt_of_lt (Nat.lt_of_succ_le hu)
  have hu5 : 0 < u^5 := pow_pos hu0 _
  have hlpos : 0 < l := (pow_pos hu0 125).trans_le hlow
  have hkp : u^5*k ≤ l-1 := by simpa [k,Nat.mul_comm] using Nat.div_mul_le_self (l-1) (u^5)
  have hkq : l-1 < (k+1)*u^5 := (Nat.div_lt_iff_lt_mul hu5).mp (Nat.lt_succ_self _)
  have hklo : u^119 ≤ k := by
    apply (Nat.le_div_iff_mul_le hu5).mpr
    rw [← pow_add, show 119+5 = 124 by decide]
    have h : 2*u^124 ≤ u^125 := by
      rw [show u^125 = u^124*u from pow_succ u 124, Nat.mul_comm (u^124) u]
      exact Nat.mul_le_mul_right _ hu
    have h' : 0 < u^124 := pow_pos hu0 _
    omega
  have hkhi : k ≤ u^121 := by
    have h : (u+1)^125 ≤ u^121*u^5 := by
      calc
        _ ≤ (2*u)^125 := Nat.pow_le_pow_left (by omega) _
        _ = (2:ℕ)^125*u^125 := mul_pow .. 
        _ ≤ u*u^125 := Nat.mul_le_mul_right _ hu2p
        _ = _ := by ring
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hu5).mpr
    have hh : l-1 < u^121*u^5 := (Nat.sub_le _ _).trans_lt (hupper.trans_le h)
    rw [Nat.succ_mul]
    omega
  have hKk : u^5+2+4*K ≤ k := by
    have h₁ : 2*u^5 ≤ u^119 := by
      have h : 2*u^5 ≤ u^6 := by
        rw [show u^6 = u^5*u from pow_succ u 5, Nat.mul_comm (u^5) u]
        exact Nat.mul_le_mul_right _ hu
      exact h.trans (Nat.pow_le_pow_right hu0 (by decide))
    have h₂ : u ≤ u^5 := Nat.le_self_pow (by decide) u
    omega
  refine ⟨k,hklo,hkhi,by omega,?_ ,hKk⟩
  rw [Nat.add_mul, one_mul, Nat.mul_comm k] at hkq
  omega

theorem final_bound :
    ∀ K : ℕ, ∃ N : ℕ, ∀ x : ℕ, N ≤ x → K*x ≤ Erdos824.h x := by
  intro K
  obtain ⟨T,hT⟩ := eventually_atTop.mp (weighted_supply.and (poly_le_two_pow 126 3))
  let U := max T (max ((2:ℕ)^125) (4*K+4))
  refine ⟨2^(U^125),fun x hx => ?_⟩
  let l := Nat.log 2 x
  let u := Nat.nthRoot 125 l
  let Y := atomLimit u
  have hx₀ : x ≠ 0 := (lt_of_lt_of_le (by positivity) hx).ne'
  have hlog : U^125 ≤ l := (Nat.le_log_iff_pow_le (by decide) hx₀).mpr hx
  have hlow : u^125 ≤ l := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hupper : l < (u+1)^125 := Nat.lt_pow_nthRoot_add_one (by decide) l
  have huU : U ≤ u := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 125
    exact (not_lt_of_ge (hh.trans hlog)) hupper
  have hu2p : (2:ℕ)^125 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans huU
  have huK : 4*K+4 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans huU
  have hu : 2 ≤ u := (show (2:ℕ) ≤ 2^125 from by norm_num).trans hu2p
  obtain ⟨k,hklo,hkhi,hkp,hkq,hKk⟩ := tuple_scale K u l hu2p huK hlow hupper
  have hsize : Y^k < x := by
    change ((2:ℕ)^(u^5))^k < x
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right (by decide) hkp).trans_le
      (Nat.pow_log_le_self 2 hx₀)
  have hxupper : x ≤ Y^k * 2^(u^5+2) := by
    refine ((Nat.lt_pow_succ_log_self (by decide : 1<2) x).le).trans ?_
    change (2:ℕ)^(l+1) ≤ (2^(u^5))^k*2^(u^5+2)
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hkq
  obtain ⟨⟨A,ha,hh⟩, he⟩ := hT u ((le_max_left _ _).trans huU)
  have H := enough_pairs u k x hu hklo hkhi he hsize A ha hh
  have hxK : 4*(K*x) ≤ (2*Y)^k := by
    have hK' : 4*K ≤ (2:ℕ)^(4*K) := (Nat.lt_pow_self (by decide)).le
    calc
      _ = (4*K)*x := by ring
      _ ≤ 2^(4*K)*(Y^k*2^(u^5+2)) := Nat.mul_le_mul hK' hxupper
      _ = Y^k*2^(u^5+2+4*K) := by rw [pow_add]; ring
      _ ≤ Y^k*2^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hKk)
      _ = _ := by rw [mul_pow, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_left (hxK.trans H) (by decide)

end Pollack824

-- Step Erdos824.erdos_824.variants.pollack_pomerance.R2.H2: hypothesis H2 of reduction Erdos824.erdos_824.variants.pollack_pomerance.R2
-- Credit: @apullin

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_pollack_pomerance_R2.H2 := by
  exact Pollack824.final_bound
