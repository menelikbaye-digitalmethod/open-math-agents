import FormalConjectures.ErdosProblems.«753»

/-!
# Erdős 753: a shorter proof of Alon's upper bound

Let `s = √(n log n)`, `m = ⌊s⌋`, `k = ⌊s / log n⌋`, `r = ⌊(k + 1) log n⌋`, so `n < (k + 1)(m + 1)`.
Take the complete `(k + 1)`-partite graph whose parts are the residue classes mod `k + 1`.
* Its complement is `m + 1`-choosable: for each residue `j`, Hall's theorem on `Fin (m + 1)` gives
  distinct colours for the vertices `j + (k + 1) i`.
* It is `r + 1`-choosable: among the maps from the colours in use to the parts, those bad for a
  given vertex are a fraction `(1 - 1 / (k + 1)) ^ (r + 1) < 1 / n`, so some map is bad for no vertex.
Altogether `(m + 1) + (r + 1) ≤ 5 s`.

Credit: reused from the incumbent proof by @senamakel are the construction (a disjoint union of
about `n / s` cliques of size about `s`, and its complement), Hall's theorem for the lists inside a
clique, the random map from colours to parts with the `piFinset` union bound, the estimate
`1 - x ≤ exp (-x)` with about `(k + 1) log n` colours, the bounds `log n ≤ s` and `1 ≤ s`, and the
constant 5. New here: residue classes indexed by `Fin (m + 1)` instead of subtype blocks, the
graph as a `comap` of `⊤`, maps on the finset of used colours, the bad count as one product of
reals, floors linked by `div_lt_iff₀` and `le_div_iff₀`, and a single self-contained proof.
-/
open Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos753.erdos_753.variants.alon := by
  classical
  refine ⟨5, by norm_num, fun n hn => ?_⟩
  have : NeZero n := ⟨by omega⟩
  rify at hn
  have q : (0 : ℝ) < n := by linarith
  have e := Real.exp_log q
  have h := Real.one_sub_inv_le_log_of_pos q
  have j := Real.log_le_self q.le
  have o := mul_inv_cancel₀ q.ne'
  rw [← Real.sqrt_eq_rpow]
  set l := Real.log n
  have p : 0 < l := by nlinarith
  have a := Real.mul_self_sqrt (by positivity : 0 ≤ n * l)
  have b : 1 ≤ √(n * l) := Real.one_le_sqrt.2 (by nlinarith)
  have d : l ≤ √(n * l) := Real.le_sqrt_of_sq_le (by nlinarith)
  set s := √(n * l)
  have f (x : ℝ) (h : 0 ≤ x) : ∃ m : ℕ, x < m + 1 ∧ m ≤ x :=
    ⟨_, Nat.lt_floor_add_one x, Nat.floor_le h⟩
  have ⟨m, M, N⟩ := f s (by linarith)
  have ⟨k, K, I⟩ := f (s / l) (by positivity)
  have ⟨r, R, S⟩ := f ((k + 1) * l) (by positivity)
  rw [div_lt_iff₀ p] at K
  rw [le_div_iff₀ p] at I
  have B : n < (k + 1) * (m + 1) := by
    rify
    nlinarith
  let t (v : Fin n) := Fin.ofNat (k + 1) v
  have X : listChromaticNumber (.comap t ⊤)ᶜ ≤ m + 1 := Nat.sInf_le fun L H => by
    have F (j : ℕ) := (all_card_le_biUnion_card_iff_exists_injective
      fun i : Fin (m + 1) => L (Fin.ofNat n (j + (k + 1) * i))).1 fun s => by
        obtain rfl | ⟨x, h⟩ := s.eq_empty_or_nonempty
        · simp
        · exact (s.card_le_univ.trans_eq (by rw [H, Fintype.card_fin])).trans
            (card_le_card (subset_biUnion_of_mem _ h))
    choose F i h using F
    let c (v : Fin n) : Fin (m + 1) := ⟨v / (k + 1), Nat.div_lt_of_lt_mul (v.2.trans B)⟩
    refine ⟨⟨fun v => F (v % (k + 1)) (c v), @fun u v a e => ?_⟩, fun v => by
      simpa [c, Nat.mod_add_div] using h (v % (k + 1)) (c v)⟩
    have z : (u : ℕ) % (k + 1) = v % (k + 1) := congrArg Fin.val (not_not.1 a.2)
    rw [z] at e
    have y : (u : ℕ) / (k + 1) = v / (k + 1) := congrArg Fin.val (i _ e)
    exact a.1 (Fin.ext (by rw [← Nat.mod_add_div u (k + 1), z, y, Nat.mod_add_div]))
  have Y : listChromaticNumber (.comap t ⊤) ≤ r + 1 := Nat.sInf_le fun L H => by
    let T := univ.biUnion L
    have ⟨g, h⟩ : ∃ g : T → Fin (k + 1), ∀ v, ∃ c : T, c.1 ∈ L v ∧ g c = t v := by
      by_contra! h
      let P (v : Fin n) := Fintype.piFinset fun c : T => if c.1 ∈ L v then {t v}ᶜ else univ
      have z : 0 < (k : ℝ) + 1 := by positivity
      have x := mul_inv_cancel₀ z.ne'
      have y0 := inv_pos.2 z
      set y := ((k : ℝ) + 1)⁻¹
      have E (v) : (#(P v) : ℝ) = (k + 1) ^ #T * (1 - y) ^ (r + 1) := by
        have q : ∏ c ∈ T, (if c ∈ L v then 1 - y else 1) = (1 - y) ^ (r + 1) := by
          rw [prod_ite_mem, inter_eq_right.2 (subset_biUnion_of_mem L (mem_univ v)), prod_const, H]
        rw [← q, ← prod_const, ← prod_mul_distrib, ← prod_coe_sort, Fintype.card_piFinset]
        push_cast
        refine prod_congr rfl fun c _ => ?_
        split_ifs <;> simp [card_compl]
        linarith
      have Q := (card_le_card (t := univ.biUnion P) fun g (_ : g ∈ univ) => by
        have ⟨v, w⟩ := h g
        exact mem_biUnion.2 ⟨v, mem_univ v, Fintype.mem_piFinset.2 fun c => by
          split_ifs <;> simp_all⟩).trans card_biUnion_le
      rify at Q
      simp [E] at Q
      have : n * (1 - y) ^ (r + 1) < 1 := calc
        _ ≤ Real.exp l * Real.exp (-y) ^ (r + 1) := by
          rw [e]
          gcongr
          · nlinarith
          · exact Real.one_sub_le_exp_neg y
        _ < _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
          push_cast
          nlinarith
      have := pow_pos z #T
      nlinarith
    choose c C h using h
    exact ⟨⟨fun v => c v, @fun u v a e => a (by rw [← h, ← h, Subtype.ext e])⟩, C⟩
  use .comap t ⊤
  rify at X Y
  linarith
