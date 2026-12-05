import FormalConjectures.ErdosProblems.«560»
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open SimpleGraph
open scoped Classical Nat

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @Erdos560.erdos_560.variants.lower_bound := by
  intro n hn
  let B := completeBipartiteGraph (Fin n) (Fin n)
  have cliqueB {V : Type} {G : SimpleGraph V} (S : Finset V) (hS : S.card = n + n)
      (hG : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) : B.IsContained G := by
    let e := finSumFinEquiv.trans (Finset.equivFinOfCardEq hS).symm
    have he : Function.Injective fun a => (e a : V) := Subtype.val_injective.comp e.injective
    exact ⟨⟨⟨fun a => (e a : V), fun {a b} h =>
      hG _ (e a).2 _ (e b).2 fun heq => h.ne (he heq)⟩, he⟩⟩
  have hne : {m : ℕ | ∃ v : ℕ, ∃ F : SimpleGraph (Fin v), F.edgeSet.ncard = m ∧
      ∀ R : SimpleGraph (Fin v), R ≤ F → B.IsContained R ∨ B.IsContained (F \ R)}.Nonempty := by
    let v := Nat.choose ((n + n) + (n + n)) (n + n)
    refine ⟨(⊤ : SimpleGraph (Fin v)).edgeSet.ncard, v, ⊤, rfl, fun R _ => ?_⟩
    let c (S : Finset (Fin v)) : Bool := decide (∃ a ∈ S, ∃ b ∈ S, R.Adj a b)
    have hcol {S : Finset (Fin v)} {d : Bool} (hm : ∀ e ⊆ S, e.card = 2 → c e = d)
        {a b : Fin v} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : decide (R.Adj a b) = d := by
      have hp : c {a, b} = decide (R.Adj a b) := decide_eq_decide.mpr ⟨by
        rintro ⟨x, hx, y, hy, h⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (R.irrefl h).elim
        · exact h
        · exact h.symm
        · exact (R.irrefl h).elim,
        fun h => ⟨a, by simp, b, by simp, h⟩⟩
      exact hp.symm.trans (hm {a, b} (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
        (Finset.card_pair_eq_two_iff.mpr hab))
    rcases Combinatorics.Diagonal.hasRamseyProperty_choose (n + n) (n + n) c Finset.univ (by simp [v]) with
      ⟨S, -, hS, hm⟩ | ⟨S, -, hS, hm⟩
    · exact Or.inr (cliqueB S hS fun a ha b hb hab => ⟨by simpa using hab, of_decide_eq_false (hcol hm ha hb hab)⟩)
    · exact Or.inl (cliqueB S hS fun a ha b hb hab => of_decide_eq_true (hcol hm ha hb hab))
  obtain ⟨v, F, hm, hR⟩ := Nat.sInf_mem hne
  let Rect := {t : Finset (Fin v) × Finset (Fin v) // t.1.card = n ∧ t.2.card = n ∧ ∀ a ∈ t.1, ∀ b ∈ t.2, F.Adj a b}
  let rEdge (t : Rect) (p : t.1.1 × t.1.2) : F.edgeSet := ⟨s(p.1.1, p.2.1), t.2.2.2 _ p.1.2 _ p.2.2⟩
  have hrInj (t : Rect) : Function.Injective (rEdge t) := fun p q h => by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · exact (F.irrefl (t.2.2.2 _ p.1.2 _ (h.1 ▸ q.2.2))).elim
  have hrCard (t : Rect) : Fintype.card (t.1.1 × t.1.2) = n ^ 2 := by
    simp [Fintype.card_prod, Fintype.card_coe, t.2.1, t.2.2.1, pow_two]
  have hcopy {G : SimpleGraph (Fin v)} (hle : G ≤ F) (f : B.Copy G) :
      ∃ t : Rect, ∀ p : t.1.1 × t.1.2, G.Adj p.1.1 p.2.1 := by
    let a (i : Fin n) := f (Sum.inl i); let b (i : Fin n) := f (Sum.inr i)
    have ha : Function.Injective a := fun _ _ h => Sum.inl.inj (f.injective h)
    have hb : Function.Injective b := fun _ _ h => Sum.inr.inj (f.injective h)
    let A := Finset.univ.image a; let A' := Finset.univ.image b
    have hcr : ∀ x ∈ A, ∀ y ∈ A', G.Adj x y := fun x hx y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact f.toHom.map_rel (by simp [B, completeBipartiteGraph])
    exact ⟨⟨(A, A'), by simp [A, Finset.card_image_of_injective _ ha],
      by simp [A', Finset.card_image_of_injective _ hb], fun x hx y hy => hle (hcr x hx y hy)⟩,
      fun p => hcr _ p.1.2 _ p.2.2⟩
  have hcolR (c : F.edgeSet → Bool) : ∃ (t : Rect) (b : Bool), ∀ p, c (rEdge t p) = b := by
    let R : SimpleGraph (Fin v) := {
      Adj a b := ∃ h : F.Adj a b, c ⟨s(a, b), h⟩ = true
      symm := ⟨fun a b ⟨h, hc⟩ => ⟨h.symm, by rwa [show (⟨s(b, a), h.symm⟩ : F.edgeSet) = ⟨s(a, b), h⟩ from Subtype.ext Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ h => F.irrefl h.choose⟩ }
    rcases hR R (fun _ _ h => h.choose) with h | h
    · obtain ⟨f⟩ := h
      obtain ⟨t, ht⟩ := hcopy (G := R) (fun _ _ h => h.choose) f
      exact ⟨t, true, fun p => (ht p).choose_spec⟩
    · obtain ⟨f⟩ := h
      obtain ⟨t, ht⟩ := hcopy (G := F \ R) (fun _ _ h => h.1) f
      refine ⟨t, false, fun p => ?_⟩
      cases he : c (rEdge t p) with
      | false => rfl
      | true => exact ((ht p).2 ⟨t.2.2.2 _ p.1.2 _ p.2.2, he⟩).elim
  have hrectB : Fintype.card Rect * n ! ^ 2 ≤ (2 * F.edgeSet.ncard) ^ n := by
    let lf (t : Rect) : Fin n ≃ t.1.1 := (Finset.equivFinOfCardEq t.2.1).symm
    let rf (t : Rect) : Fin n ≃ t.1.2 := (Finset.equivFinOfCardEq t.2.2.1).symm
    let darts (t : Rect × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : Fin n → F.Dart := fun i =>
      ⟨((lf t.1 (t.2.1 i)).1, (rf t.1 (t.2.2 i)).1), t.1.2.2.2 _ (lf t.1 (t.2.1 i)).2 _ (rf t.1 (t.2.2 i)).2⟩
    have eqS {s t : Finset (Fin v)} (e : Fin n ≃ s) (f : Fin n ≃ t) (h : ∀ i, (e i : Fin v) = f i) : s = t := by
      ext x; constructor <;> intro hx
      · obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
        have hx' : (e i : Fin v) = x := congrArg Subtype.val hi
        rw [← hx', h]; exact (f i).2
      · obtain ⟨i, hi⟩ := f.surjective ⟨x, hx⟩
        have hx' : (f i : Fin v) = x := congrArg Subtype.val hi
        rw [← hx', ← h]; exact (e i).2
    have hinj : Function.Injective darts := by
      rintro ⟨s, σ, τ⟩ ⟨t, σ', τ'⟩ h
      have hl (i : Fin n) : (lf s (σ i)).1 = (lf t (σ' i)).1 := congrArg (fun f => (f i).fst) h
      have hr (i : Fin n) : (rf s (τ i)).1 = (rf t (τ' i)).1 := congrArg (fun f => (f i).snd) h
      have hst : s = t := Subtype.ext (Prod.ext (eqS (σ.trans (lf s)) (σ'.trans (lf t)) hl)
        (eqS (τ.trans (rf s)) (τ'.trans (rf t)) hr))
      subst t
      rw [Equiv.ext fun i => (lf s).injective (Subtype.ext (hl i)),
        Equiv.ext fun i => (rf s).injective (Subtype.ext (hr i))]
    have he : F.edgeFinset.card = F.edgeSet.ncard := by simp [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    simpa [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
      F.dart_card_eq_twice_card_edges, he, pow_two, Nat.mul_assoc] using Fintype.card_le_of_injective darts hinj
  let E := F.edgeSet
  let Bad (i : Rect × Bool) := {c : E → Bool // ∀ p, c (rEdge i.1 p) = i.2}
  letI (i : Rect × Bool) : Fintype (Bad i) := inferInstanceAs (Fintype {c : E → Bool // ∀ p, c (rEdge i.1 p) = i.2})
  have hE : Fintype.card E = F.edgeSet.ncard := (Nat.card_eq_fintype_card (α := E)).symm
  obtain ⟨t0, -⟩ := hcolR (fun _ => false)
  have hsq : n ^ 2 ≤ F.edgeSet.ncard := by
    rw [← hrCard t0, ← hE]; exact Fintype.card_le_of_injective (rEdge t0) (hrInj t0)
  have hcolors : 2 ^ F.edgeSet.ncard ≤ (2 * Fintype.card Rect) * 2 ^ (F.edgeSet.ncard - n ^ 2) := calc
    2 ^ F.edgeSet.ncard = Fintype.card (E → Bool) := by simp [hE]
    _ ≤ Fintype.card (Sigma Bad) := Fintype.card_le_of_surjective (fun x : Sigma Bad => x.2.1)
      fun c => let ⟨t, b, ht⟩ := hcolR c; ⟨⟨(t, b), c, ht⟩, rfl⟩
    _ = ∑ i : Rect × Bool, Fintype.card (Bad i) := Fintype.card_sigma
    _ ≤ ∑ _ : Rect × Bool, 2 ^ (F.edgeSet.ncard - n ^ 2) := Finset.sum_le_sum fun i _ => by
      let rest := {e : E // e ∉ Set.range (rEdge i.1)}
      have hinj : Function.Injective (fun c : Bad i => fun e : rest => c.1 e.1) := fun c d h =>
        Subtype.ext <| funext fun e => if he : e ∈ Set.range (rEdge i.1) then
          let ⟨p, hp⟩ := he; hp ▸ (c.2 p).trans (d.2 p).symm
        else congrFun h ⟨e, he⟩
      have hrest : Fintype.card rest = F.edgeSet.ncard - n ^ 2 := by
        rw [Fintype.card_subtype_compl (fun e => e ∈ Set.range (rEdge i.1)), hE,
          Fintype.card_congr (Equiv.ofInjective (rEdge i.1) (hrInj i.1)).symm, hrCard]
      simpa [Fintype.card_fun, hrest] using Fintype.card_le_of_injective _ hinj
    _ = _ := by simp [Fintype.card_prod, mul_comm]
  rw [show 2 ^ F.edgeSet.ncard = 2 ^ (n ^ 2) * 2 ^ (F.edgeSet.ncard - n ^ 2) by
    rw [← pow_add, Nat.add_sub_of_le hsq]] at hcolors
  have hcount : 2 ^ (n ^ 2) * n ! ^ 2 ≤ 2 * (2 * F.edgeSet.ncard) ^ n :=
    (Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right hcolors (by positivity))).trans <| by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hrectB
  rw [hm] at hcount
  set m := sInf {m : ℕ | ∃ v : ℕ, ∃ F : SimpleGraph (Fin v), F.edgeSet.ncard = m ∧
      ∀ R : SimpleGraph (Fin v), R ≤ F → B.IsContained R ∨ B.IsContained (F \ R)}
  by_contra! hmb
  have hmb' : (m : ℝ) ≤ 1 / 60 * (n : ℝ) ^ 2 * 2 ^ n := hmb
  let K : ℝ := 2 ^ (n ^ 2) * (n ! : ℝ) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hreal : K ≤ 2 * (2 * (m : ℝ)) ^ n := by dsimp [K]; exact_mod_cast hcount
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) * m) (by linarith only [hmb'] : (2 : ℝ) * m ≤ ((n : ℝ) ^ 2 * 2 ^ n) / 30) n
  have hfac1 : (n : ℝ) ^ n ≤ 3 ^ n * (n ! : ℝ) := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).mp <|
    (Real.pow_div_factorial_le_exp n (by positivity) n).trans <| by
      rw [show Real.exp n = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul, mul_one]]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le n
  have hfac := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) ^ n) hfac1 2
  have hfrac : 2 * (3 / 10 : ℝ) ^ n < 1 := by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3 / 10) (by norm_num) (show 1 ≤ n by omega)
    norm_num at this; linarith
  have hc : K < K := calc
    K ≤ 2 * (2 * (m : ℝ)) ^ n := hreal
    _ ≤ 2 * (((n : ℝ) ^ 2 * 2 ^ n) / 30) ^ n := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (2 * (1 / 30 : ℝ) ^ n * 2 ^ (n ^ 2)) * ((n : ℝ) ^ n) ^ 2 := by
      rw [div_eq_mul_inv, ← one_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_two, Nat.mul_comm 2 n]; ring
    _ ≤ (2 * (1 / 30 : ℝ) ^ n * 2 ^ (n ^ 2)) * ((3 : ℝ) ^ n * (n ! : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (2 * (3 / 10 : ℝ) ^ n) * K := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]
      dsimp [K]; rw [show 2 * (1 / 30 : ℝ) ^ n * 2 ^ (n ^ 2) * ((9 : ℝ) ^ n * (n ! : ℝ) ^ 2) =
        2 * ((1 / 30 : ℝ) ^ n * (9 : ℝ) ^ n) * (2 ^ (n ^ 2) * (n ! : ℝ) ^ 2) by ring, ← mul_pow]; norm_num
    _ < K := by simpa using mul_lt_mul_of_pos_right hfrac hK
  exact lt_irrefl _ hc
