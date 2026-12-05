import FormalConjectures.ErdosProblems.«775»
open Finset SimpleGraph
namespace Sp

inductive V (k h : ℕ) (w : Fin k → ℕ)
  | ctrl (i : Fin k)
  | base (i : Fin k) (j : Fin (w i + 1))
  | row (i : Fin h) (j : Fin (2 * i.val + 2))
  | star
  | z (b : Bool)
  deriving DecidableEq, Fintype

variable {k h : ℕ} {w : Fin k → ℕ}

def adjP (hi : Fin h ↪ Fin k) : V k h w → V k h w → Prop
  | .ctrl i, .base j _ | .base j _, .ctrl i => i ≠ j
  | .ctrl i, .row j _ | .row j _, .ctrl i => i ∉ Set.range hi ∨ i = hi j
  | .ctrl i, .z _ | .z _, .ctrl i => i ∈ Set.range hi
  | .row _ j, .z b | .z b, .row _ j => b = false ∨ 0 < j.val
  | .star, .row .. | .row .., .star | .z _, .z _ | .z _, .star | .star, .z _
  | .z _, .base .. | .base .., .z _ => False
  | _, _ => True

def G (hi : Fin h ↪ Fin k) : SimpleGraph (V k h w) where
  Adj v t := v ≠ t ∧ adjP hi v t
  symm := ⟨fun v t ⟨hne, ht⟩ => ⟨hne.symm, by cases v <;> cases t <;> simp_all [adjP, eq_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma wit {α : Type} [Fintype α] (H : SimpleGraph α) (p : α → Prop) [DecidablePred p]
    (cl : ∀ x, p x → ∀ y, p y → x ≠ y → H.Adj x y) (ma : ∀ x, ¬ p x → ∃ y, p y ∧ ¬ H.Adj x y) :
    (univ.filter p).card ∈ H.cliqueSizes :=
  ⟨_, ⟨fun x hx y hy => cl x (mem_filter.mp hx).2 y (mem_filter.mp hy).2,
    fun T hT hsub x hx => by
      simp only [mem_filter, mem_univ, true_and]; by_contra hn
      obtain ⟨y, hy, hxy⟩ := ma x hn
      exact hxy (hT hx (hsub (mem_filter.mpr ⟨mem_univ _, hy⟩)) fun he => hn (he ▸ hy))⟩, rfl⟩

def mid (S : Finset (Fin k)) : V k h w → Prop | .ctrl i => i ∈ S | .base i _ => i ∉ S | .star => True | _ => False
def upp (S : Finset (Fin k)) : V k h w → Prop | .ctrl i => i ∈ S | .base i _ => i ∉ S | .row .. => True | _ => False
def low (hi : Fin h ↪ Fin k) (r : Fin h) (b : Bool) : V k h w → Prop
  | .ctrl i => i = hi r | .row i j => i = r ∧ (b = false ∨ 0 < j.val) | .z a => a = b | _ => False

instance (S : Finset (Fin k)) : DecidablePred (mid (w := w) (h := h) S) := fun v => by cases v <;> simp only [mid] <;> infer_instance
instance (S : Finset (Fin k)) : DecidablePred (upp (w := w) (h := h) S) := fun v => by cases v <;> simp only [upp] <;> infer_instance
instance (hi : Fin h ↪ Fin k) (r : Fin h) (b : Bool) : DecidablePred (low (w := w) hi r b) := fun v => by cases v <;> simp only [low] <;> infer_instance

lemma midM (hi : Fin h ↪ Fin k) (S : Finset (Fin k)) :
    (univ.filter (mid (h := h) (w := w) S)).card ∈ (G (w := w) hi).cliqueSizes := by
  classical
  refine wit _ _ (fun x hx y hy hne => ⟨hne, by cases x <;> cases y <;> simp_all [mid, adjP] <;> grind⟩) fun x hx => ?_
  cases x with
  | ctrl i => exact ⟨.base i 0, hx, by simp [G, adjP]⟩
  | base i _ => exact ⟨.ctrl i, by simpa [mid] using hx, by simp [G, adjP]⟩
  | row i j => exact ⟨.star, trivial, by simp [G, adjP]⟩
  | z a => exact ⟨.star, trivial, by simp [G, adjP]⟩
  | star => exact (hx trivial).elim

lemma uppM (hi : Fin h ↪ Fin k) (S : Finset (Fin k)) (lo : ∀ i ∈ S, i ∉ Set.range hi) (r : Fin h) :
    (univ.filter (upp (h := h) (w := w) S)).card ∈ (G (w := w) hi).cliqueSizes := by
  classical
  refine wit _ _ (fun x hx y hy hne => ⟨hne, by cases x <;> cases y <;> simp_all [upp, adjP] <;> grind⟩) fun x hx => ?_
  cases x with
  | ctrl i => exact ⟨.base i 0, hx, by simp [G, adjP]⟩
  | base i _ => exact ⟨.ctrl i, by simpa [upp] using hx, by simp [G, adjP]⟩
  | star => exact ⟨.row r 0, trivial, by simp [G, adjP]⟩
  | row i j => exact (hx trivial).elim
  | z _ => exact ⟨.base (hi r) 0, fun h => lo _ h ⟨r, rfl⟩, by simp [G, adjP]⟩

lemma lowM (hi : Fin h ↪ Fin k) (r : Fin h) (b : Bool) :
    (univ.filter (low (w := w) hi r b)).card ∈ (G (w := w) hi).cliqueSizes := by
  classical
  refine wit _ _ (fun x hx y hy hne => ⟨hne, by cases x <;> cases y <;> simp_all [low, adjP]⟩) fun x hx => ?_
  cases x with
  | ctrl i => by_cases h' : i ∈ Set.range hi
              · exact ⟨.row r ⟨1, by omega⟩, ⟨rfl, Or.inr Nat.zero_lt_one⟩, fun hc => hc.2.elim (fun hn => hn h') hx⟩
              · exact ⟨.z b, rfl, fun hc => h' hc.2⟩
  | base i j => exact ⟨.z b, rfl, by simp [G, adjP]⟩
  | star => exact ⟨.z b, rfl, by simp [G, adjP]⟩
  | z a => exact ⟨.z b, rfl, by simp [G, adjP]⟩
  | row i j => by_cases h' : i = r
               · exact ⟨.z b, rfl, by simpa [G, adjP, low, h'] using hx⟩
               · exact ⟨.ctrl (hi r), rfl, by simp [G, adjP, Ne.symm h']⟩

lemma sumV (f : V k h w → ℕ) :
    ∑ v, f v = (∑ i, f (.ctrl i)) + (∑ i, ∑ j, f (.base i j)) + (∑ i, ∑ j, f (.row i j)) + f .star + f (.z true) + f (.z false) := by
  rw [← (V.proxyTypeEquiv k h w).sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, Fintype.sum_bool]; ac_rfl

lemma blk (S : Finset (Fin k)) :
    ((∑ i, if i ∈ S then 1 else 0) + ∑ i, ∑ _j : Fin (w i + 1), if i ∉ S then 1 else 0) = k + ∑ i ∈ Sᶜ, w i := by
  rw [show Sᶜ = univ.filter (· ∉ S) by ext; simp, sum_filter, ← sum_add_distrib]
  exact (sum_congr rfl (g := fun i => 1 + if i ∉ S then w i else 0)
    fun i _ => by by_cases hi : i ∈ S <;> simp [hi, add_comm]).trans (by simp [sum_add_distrib])

def cap (W m : ℕ) := min W (2 ^ m - 1)
def wt (W i : ℕ) := min (2 ^ i) (W - (2 ^ i - 1))

lemma capS (W m : ℕ) : cap W (m + 1) = cap W m + wt W m := by
  simp only [cap, wt, pow_succ]; have : 0 < 2 ^ m := pow_pos (by decide) _; omega

lemma sumW (W k : ℕ) : (∑ i : Fin k, wt W i.val) = cap W k := by
  induction k with | zero => simp [cap] | succ k ih => rw [Fin.sum_univ_castSucc, capS]; simpa using congrArg (· + wt W k) ih

lemma rep {k : ℕ} (W m : ℕ) (hm : m ≤ k) (d : ℕ) (hd : d ≤ cap W m) :
    ∃ S : Finset (Fin k), (∀ i ∈ S, i.val < m) ∧ (∑ i ∈ S, wt W i.val) = d := by
  induction m generalizing d with
  | zero =>
    have : d = 0 := by simpa [cap] using hd
    exact ⟨∅, by simp, by simp [this]⟩
  | succ m ih =>
    by_cases hh : d ≤ cap W m
    · obtain ⟨S, hS, hs⟩ := ih (by omega) d hh; exact ⟨S, fun i hi => Nat.lt_succ_of_lt (hS i hi), hs⟩
    · have := capS W m
      have : wt W m ≤ cap W m + 1 := by unfold wt cap; have : 0 < 2 ^ m := pow_pos (by decide) _; omega
      obtain ⟨S, hS, hs⟩ := ih (by omega) (d - wt W m) (by omega)
      let x : Fin k := ⟨m, by omega⟩
      have hnot : x ∉ S := fun hx => Nat.lt_irrefl m (hS x hx)
      refine ⟨insert x S, fun i hi => (mem_insert.mp hi).elim (fun e => e ▸ Nat.lt_succ_self _) fun hi => Nat.lt_succ_of_lt (hS i hi), ?_⟩
      rw [sum_insert hnot, hs]; change wt W m + _ = _; omega

def lh (h : ℕ) : Fin h ↪ Fin (2 * h) :=
  ⟨fun i => ⟨h + i.val, by omega⟩, fun a b e => Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)⟩

def rows (h : ℕ) := ∑ i : Fin h, (2 * i.val + 2)

lemma rowsEq (h : ℕ) : rows h = h * (h + 1) := by
  induction h with | zero => simp [rows] | succ h ih => unfold rows at *; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring

end Sp

open Sp in
theorem OMA.solution : type_of% @Erdos775.erdos_775.variants.spencer := by
  refine ⟨2 ^ 40, fun n => ?_⟩
  let l := Nat.log 2 n
  have hlog : (l : ℝ) ≤ Real.logb 2 n := by simpa only [Nat.cast_ofNat] using Real.natLog_le_logb n 2
  have up : n < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide) n
  by_cases small : l < 40
  · refine ⟨⊥, ?_⟩
    have hn : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast up.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) (SimpleGraph.cliqueSizes (⊥ : SimpleGraph (Fin n))).ncard]
  let h := l / 2 + 1
  let W := n - (4 * h + rows h + 3)
  have rh : l + 1 ≤ 2 * h ∧ 2 * h ≤ l + 2 ∧ 10 ≤ h ∧ h ≤ l := by dsimp [h]; omega
  have hlowN : 2 ^ h ≤ n := (Nat.pow_le_pow_right (by decide) rh.2.2.2).trans
    (Nat.pow_log_le_self _ fun he => by simp [he, l] at small)
  have hupN : n < 2 ^ (2 * h) := up.trans_le (Nat.pow_le_pow_right (by decide) rh.1)
  have hpl : 2 * rows h + 4 * h + 4 ≤ 2 ^ h := by
    rw [rowsEq]; induction h, rh.2.2.1 using Nat.le_induction with | base => decide | succ k _ ih => rw [pow_succ]; nlinarith
  have hsize : n = 4 * h + W + rows h + 3 := by dsimp [W]; omega
  have hW : W < 2 ^ (2 * h) := by omega
  have hA : rows h ≤ cap W h := by unfold cap; omega
  have full : cap W (2 * h) = W := by unfold cap; omega
  let wf (i : Fin (2 * h)) := wt W i.val
  let H := G (w := wf) (lh h)
  have hc : Fintype.card (V (2 * h) h wf) = n := by
    have := sumV (h := h) (w := wf) (fun _ => 1)
    have hr' : ∑ i : Fin h, (2 * i.val + 2) = rows h := rfl
    simp [sum_add_distrib] at this hr'
    have hw' : ∑ i : Fin (2 * h), wf i = W := (sumW W (2 * h)).trans full
    omega
  let e := Fintype.equivFinOfCardEq hc
  have hcon (d : ℕ) (hd : 3 ≤ d) (hu : d ≤ 2 * h + W + rows h) : d ∈ H.cliqueSizes := by
    by_cases sm : d ≤ 2 * h + 2
    · let r : Fin h := ⟨(d - 3) / 2, by omega⟩; let b : Bool := decide (d % 2 = 1)
      have hm := lowM (w := wf) (lh h) r b
      have hcard (r' : Fin h) (b' : Bool) : (univ.filter (low (w := wf) (lh h) r' b')).card = 2 * r'.val + (if b' then 3 else 4) := by
        rw [show (univ.filter (low (w := wf) (lh h) r' b')).card = ∑ x, if low (w := wf) (lh h) r' b' x then 1 else 0 by
          simpa using (Finset.sum_boole (R := ℕ) _ univ).symm, sumV]
        cases b' <;> simp [low]
        · omega
        · have hz (x : Fin h) : (univ.filter fun j : Fin (2 * x.val + 2) => x = r' ∧ 0 < j).card = if x = r' then 2 * x.val + 1 else 0 := by
            split_ifs with hx
            · rw [show (univ.filter fun j : Fin (2 * x.val + 2) => x = r' ∧ 0 < j) = univ.erase 0 by
                ext j; simp [hx, Fin.lt_def, Nat.pos_iff_ne_zero], card_erase_of_mem (mem_univ _)]; simp
            · simp [hx]
          simp_rw [hz]; simp; omega
      rw [hcard r b] at hm; convert hm using 1; dsimp [r, b]; simp only [decide_eq_true_eq]; split_ifs <;> omega
    by_cases md : d ≤ 2 * h + W + 1
    · obtain ⟨S, _, hs⟩ := rep (k := 2 * h) W (2 * h) le_rfl (d - (2 * h + 1)) (by omega)
      have hm := midM (h := h) (w := wf) (lh h) Sᶜ
      have hcard : (univ.filter (mid (h := h) (w := wf) Sᶜ)).card = 2 * h + (∑ i ∈ S, wf i) + 1 := by
        rw [show (univ.filter _).card = ∑ x, if mid (h := h) (w := wf) Sᶜ x then 1 else 0 by
          simpa using (Finset.sum_boole (R := ℕ) _ univ).symm, sumV]; simp [mid]
        simpa [compl_compl] using blk (w := wf) Sᶜ
      rwa [hcard, show (∑ i ∈ S, wf i) = d - (2 * h + 1) from hs, show 2 * h + (d - (2 * h + 1)) + 1 = d by omega] at hm
    · obtain ⟨S, hl, hs⟩ := rep (k := 2 * h) W h (by omega) (2 * h + W + rows h - d) (by omega)
      have hlo : ∀ i ∈ S, i ∉ Set.range (lh h) := fun i hi ⟨j, e⟩ => by
        have ht := hl _ hi; rw [← e] at ht; change h + j.val < h at ht; omega
      have hm := uppM (h := h) (w := wf) (lh h) S hlo ⟨0, by omega⟩
      have hcard : (univ.filter (upp (h := h) (w := wf) S)).card = 2 * h + (∑ i ∈ Sᶜ, wf i) + rows h := by
        rw [show (univ.filter _).card = ∑ x, if upp (h := h) (w := wf) S x then 1 else 0 by
          simpa using (Finset.sum_boole (R := ℕ) _ univ).symm, sumV]; simp [upp, rows]
        simpa using blk (w := wf) S
      have tot := sum_add_sum_compl S wf
      rw [show (∑ i, wf i) = W from (sumW W _).trans full] at tot
      rwa [hcard, show 2 * h + (∑ i ∈ Sᶜ, wf i) + rows h = d by change (∑ i ∈ S, wf i) = _ at hs; omega] at hm
  refine ⟨H.map e.toEmbedding, ?_⟩
  classical
  have htr : Set.Icc 3 (2 * h + W + rows h) ⊆ (H.map e.toEmbedding).cliqueSizes := fun d hd => by
    obtain ⟨S, hS, rfl⟩ := hcon d hd.1 hd.2
    refine ⟨S.map e.toEmbedding, ⟨hS.1.finsetMap, fun T hT hsub => ?_⟩, card_map _⟩
    let U := T.map e.symm.toEmbedding
    have hUT : U.map e.toEmbedding = T := by ext; simp [U]
    have heq := hS.2 (isClique_map_image_iff.mp (by rwa [← hUT, coe_map] at hT)) fun x hx => by
      simpa [U] using hsub (mem_map.mpr ⟨x, hx, rfl⟩)
    rw [← hUT]; exact map_subset_map.mpr heq
  have hb := Set.ncard_le_ncard htr ((Set.finite_Iic n).subset fun d ⟨S, _, e⟩ => e ▸ by simpa using S.card_le_univ)
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hb
  have hG' : (n : ℝ) ≤ ((H.map e.toEmbedding).cliqueSizes.ncard : ℝ) + 2 * (h : ℝ) + 5 := by exact_mod_cast (by omega : n ≤ _ + 2 * h + 5)
  have hh' : 2 * (h : ℝ) ≤ (l : ℝ) + 2 := by exact_mod_cast rh.2.1
  linarith
