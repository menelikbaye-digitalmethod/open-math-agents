import OMAStatements.S_mo_458440

namespace Mo458440

open OMA.S_mo_458440 Function Set

abbrev Index := Σ n : ℕ, Group (Fin n)
def Carrier (i : Index) := Fin i.1
instance (i : Index) : Group (Carrier i) := i.2
instance (i : Index) : Finite (Carrier i) := inferInstanceAs (Finite (Fin i.1))

abbrev Product := ∀ i : Index, Carrier i

lemma free_covers : CoversFinite (FreeGroup ℕ) := by
  intro F _ _
  obtain ⟨f, hf⟩ := exists_surjective_nat F
  refine ⟨FreeGroup.lift f, ?_⟩
  intro y
  obtain ⟨n, rfl⟩ := hf y
  exact ⟨FreeGroup.of n, FreeGroup.lift_apply_of⟩

lemma product_covers : CoversFinite Product := by
  classical
  intro F _ _
  let : Fintype F := Fintype.ofFinite F
  let e := (Fintype.equivFin F).symm
  let i : Index := ⟨Fintype.card F, e.group⟩
  let E : Carrier i ≃* F := by
    change @MulEquiv (Fin (Fintype.card F)) F e.mul _
    exact e.mulEquiv
  refine ⟨E.toMonoidHom.comp (Pi.evalMonoidHom Carrier i), ?_⟩
  exact E.surjective.comp (Function.surjective_eval i)

lemma solve_equations {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (a : ℕ → G) (p : ℕ → ℕ) :
    ∃ x : ℕ → G, ∀ i, x i = a i * x (i + 1) ^ p i := by
  let K (n : ℕ) : Set (ℕ → G) := ⋂ i : ℕ, ⋂ (_ : i < n), {x | x i = a i * x (i + 1) ^ p i}
  have hcl (n : ℕ) : IsClosed (K n) := by
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_apply i)
      (continuous_const.mul ((continuous_apply (i + 1)).pow (p i)))
  have hne (n : ℕ) : (K n).Nonempty := by
    have hsol (a : ℕ → G) (p : ℕ → ℕ) :
        ∃ x : ℕ → G, ∀ i < n, x i = a i * x (i + 1) ^ p i := by
      induction n generalizing a p with
      | zero =>
          exact ⟨fun _ => 1, fun i hi => (Nat.not_lt_zero i hi).elim⟩
      | succ n ih =>
          obtain ⟨x, hx⟩ := ih (fun i => a (i + 1)) (fun i => p (i + 1))
          refine ⟨fun i => i.casesOn (a 0 * x 0 ^ p 0) x, ?_⟩
          intro i hi
          cases i with
          | zero => rfl
          | succ i => exact hx i (by omega)
    obtain ⟨x, hx⟩ := hsol a p
    exact ⟨x, mem_iInter.mpr fun i => mem_iInter.mpr (hx i)⟩
  have hdesc (n : ℕ) : K (n + 1) ⊆ K n := by
    simp only [K, mem_iInter, mem_ofPred_eq, subset_def]
    intro x hx i hi
    exact hx i (by omega)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hdesc hne (hcl 0).isCompact hcl
  exact ⟨x, fun i => (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx (i + 1)) i)) i.lt_succ_self⟩

def value {G : Type*} [Group G] {p : ℕ} (f : G →* Multiplicative (ZMod p))
    (x : G) : ZMod p := Multiplicative.toAdd (f x)

lemma value_mul {G : Type*} [Group G] {p : ℕ} (f : G →* Multiplicative (ZMod p))
    (a b : G) : value f (a * b) = value f a + value f b :=
  congrArg Multiplicative.toAdd (map_mul f a b)

lemma value_pow {G : Type*} [Group G] {p : ℕ} (f : G →* Multiplicative (ZMod p))
    (x : G) (n : ℕ) : value f (x ^ n) = (n : ZMod p) * value f x := by
  simp only [value, map_pow, toAdd_pow, nsmul_eq_mul]

noncomputable def prefixMap {G : Type*} [Group G] (p : ℕ → ℕ)
    (f : ∀ i, G →* Multiplicative (ZMod (p i))) (z : ∀ i, ZMod (p i)) : ℕ → G → G
  | 0 => id
  | n + 1 => fun x => prefixMap p f z n
      (invFun (value (f n) ∘ prefixMap p f z n) (z n) * x ^ p n)

lemma prefix_affine {G : Type*} [Group G] (p : ℕ → ℕ) (hp : StrictMono p)
    (hp' : ∀ i, (p i).Prime)
    (f : ∀ i, G →* Multiplicative (ZMod (p i))) (z : ∀ i, ZMod (p i))
    (n j : ℕ) (h : n ≤ j) :
    ∃ A B : ZMod (p j), B ≠ 0 ∧ ∀ x, value (f j) (prefixMap p f z n x) =
      A + B * value (f j) x := by
  have : Fact (p j).Prime := ⟨hp' j⟩
  induction n with
  | zero => exact ⟨0, 1, one_ne_zero, by simp [prefixMap]⟩
  | succ n ih =>
      obtain ⟨A, B, hB, he⟩ := ih (by omega)
      let a := invFun (value (f n) ∘ prefixMap p f z n) (z n)
      have hpn : (p n : ZMod (p j)) ≠ 0 := by
        intro hz
        have hd := (ZMod.natCast_eq_zero_iff (p n) (p j)).mp hz
        exact (not_le_of_gt (hp (show n < j by omega))) (Nat.le_of_dvd (hp' n).pos hd)
      refine ⟨A + B * value (f j) a, B * (p n : ZMod (p j)), mul_ne_zero hB hpn, ?_⟩
      intro x
      change value (f j) (prefixMap p f z n (a * x ^ p n)) = _
      rw [he, value_mul, value_pow]
      ring

lemma realizes {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (p : ℕ → ℕ) (hp : StrictMono p)
    (hp' : ∀ i, (p i).Prime)
    (f : ∀ i, G →* Multiplicative (ZMod (p i))) (hf : ∀ i, Surjective (f i))
    (z : ∀ i, ZMod (p i)) :
    ∃ x : G, ∀ i, value (f i) x = z i := by
  let a (i : ℕ) := invFun (value (f i) ∘ prefixMap p f z i) (z i)
  have ha (i : ℕ) : value (f i) (prefixMap p f z i (a i)) = z i := by
    have : Fact (p i).Prime := ⟨hp' i⟩
    obtain ⟨A, B, hB, he⟩ := prefix_affine p hp hp' f z i i le_rfl
    have hs : Surjective (value (f i) ∘ prefixMap p f z i) := by
      intro y
      obtain ⟨x, hx⟩ := hf i (Multiplicative.ofAdd ((y - A) / B))
      refine ⟨x, ?_⟩
      change value (f i) (prefixMap p f z i x) = y
      rw [he, show value (f i) x = (y - A) / B from congrArg Multiplicative.toAdd hx]
      field_simp [hB]
      ring
    exact rightInverse_invFun hs (z i)
  obtain ⟨x, hx⟩ := solve_equations a p
  have hpref (n : ℕ) : prefixMap p f z n (x n) = x 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
        change prefixMap p f z n (a n * x (n + 1) ^ p n) = x 0
        rw [← hx n, ih]
  refine ⟨x 0, fun i => ?_⟩
  have hpi : value (f i) (x i) = value (f i) (a i) := by
    rw [hx i, value_mul, value_pow, ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨A, B, _, he⟩ := prefix_affine p hp hp' f z i i le_rfl
  rw [← hpref i, he, hpi, ← he, ha]

lemma prime_infinite : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

end Mo458440

open OMA.S_mo_458440 Mo458440 Function

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458440.main) := by
  classical
  rintro ⟨S, g, h⟩
  let : Group S := g
  obtain ⟨hS, hU⟩ := h
  obtain ⟨q, hq⟩ := hU (FreeGroup ℕ) free_covers
  let : Countable S := hq.countable
  obtain ⟨e, he⟩ := exists_surjective_nat S
  obtain ⟨r, hr⟩ := hU Product product_covers
  let p := Nat.nth Nat.Prime
  have hp : StrictMono p := Nat.nth_strictMono prime_infinite
  have hp' : ∀ i, (p i).Prime := Nat.nth_mem_of_infinite prime_infinite
  have hf (i : ℕ) : ∃ f : S →* Multiplicative (ZMod (p i)), Function.Surjective f := by
    have : NeZero (p i) := ⟨(hp' i).ne_zero⟩
    exact hS _
  choose f fs using hf
  let z (i : ℕ) : ZMod (p i) := value (f i) (e i) + 1
  let (i : Index) : TopologicalSpace (Carrier i) := ⊥
  let (i : Index) : DiscreteTopology (Carrier i) := ⟨rfl⟩
  obtain ⟨x, hx⟩ := realizes p hp hp' (fun i => (f i).comp r)
    (fun i => (fs i).comp hr) z
  obtain ⟨i, hi⟩ := he (r x)
  have : Fact (p i).Prime := ⟨hp' i⟩
  have hxi := hx i
  change value (f i) (r x) = value (f i) (e i) + 1 at hxi
  rw [hi] at hxi
  have hone : (0 : ZMod (p i)) = 1 := add_left_cancel (by
    simpa only [add_zero] using hxi : value (f i) (r x) + 0 = value (f i) (r x) + 1)
  exact zero_ne_one hone
