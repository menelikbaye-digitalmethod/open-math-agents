import OMAStatements.S_arxiv_2112_13202

/-!
For F equal to two disjoint edges, the proposed graph is a star. A triangle
and isolated vertices are F-free and contain strictly more triangles.
Triangle counts are shift-monotone: keep surviving labelled triangles, and
interchange i and j in the others. The resulting triangles are new, so the
two classes of images are disjoint.
-/
namespace OMA.P_arxiv_2112_13202
open OMA.S_arxiv_2112_13202

abbrev K := (⊤ : SimpleGraph (Fin 3))

def Good {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin 3 ↪ Fin n) : Prop :=
  ∀ ⦃x y : Fin 3⦄, x ≠ y → G.Adj (f x) (f y)

def flip {n : ℕ} (i j : Fin n) (f : Fin 3 ↪ Fin n) :=
  f.trans (Equiv.swap i j).toEmbedding

theorem bothGood {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} {f : Fin 3 ↪ Fin n}
    (hf : Good G f) (hs : Good G (flip i j f)) : Good (shift G i j) f := by
  intro x y hxy
  have h := hf hxy
  have s := hs hxy
  change G.Adj (Equiv.swap i j (f x)) (Equiv.swap i j (f y)) at s
  simp only [shift]
  split <;> first | (split <;> tauto) | tauto

theorem moveGood {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} {f : Fin 3 ↪ Fin n}
    (hf : Good G f) (hl : ¬ Good (shift G i j) f) : Good (shift G i j) (flip i j f) := by
  classical
  have hj : j ∈ Set.range f := by
    by_contra h
    apply hl
    intro x y hxy
    have hx : f x ≠ j := fun e => h ⟨x, e⟩
    have hy : f y ≠ j := fun e => h ⟨y, e⟩
    simp only [shift, hx, hy, or_self, if_false]
    split <;> simp [hf hxy]
  have hi : i ∉ Set.range f := by
    intro hi
    apply hl
    apply bothGood hf
    have mem (a : Fin 3) : Equiv.swap i j (f a) ∈ Set.range f := by
      by_cases ha : f a = i
      · simpa [ha] using hj
      by_cases hb : f a = j
      · simpa [hb] using hi
      simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using Set.mem_range_self a
    intro x y hxy
    obtain ⟨a, ha⟩ := mem x
    obtain ⟨b, hb⟩ := mem y
    change G.Adj (Equiv.swap i j (f x)) (Equiv.swap i j (f y))
    rw [← ha, ← hb]
    apply hf
    intro e
    exact hxy (f.injective ((Equiv.swap i j).injective (ha.symm.trans (e ▸ hb))))
  intro x y hxy
  have hx : f x ≠ i := fun e => hi ⟨x,e⟩
  have hy : f y ≠ i := fun e => hi ⟨y,e⟩
  change (shift G i j).Adj (Equiv.swap i j (f x)) (Equiv.swap i j (f y))
  by_cases ax : f x = j <;> by_cases ay : f y = j
  · exact False.elim (hxy (f.injective (ax.trans ay.symm)))
  · have old := hf hxy
    rw [ax] at old
    simp [shift, ax, Equiv.swap_apply_of_ne_of_ne hy ay, old]
  · have old := hf hxy
    rw [ay] at old
    simp [shift, ay, Equiv.swap_apply_of_ne_of_ne hx ax, old]
  · simp [shift, Equiv.swap_apply_of_ne_of_ne hx ax, Equiv.swap_apply_of_ne_of_ne hy ay,
      hx, hy, ax, ay, hf hxy]

theorem triangleShift : ShiftMonotone K := by
  classical
  intro n G i j _
  let move (a : Copies K G) : Copies K (shift G i j) :=
    if h : Good (shift G i j) a.1 then ⟨a.1, h⟩
    else ⟨flip i j a.1, moveGood a.2 h⟩
  refine ⟨⟨move, ?_⟩⟩
  intro a b he
  have eq := congrArg Subtype.val he
  dsimp only [move] at eq
  split at eq <;> rename_i ha <;> split at eq <;> rename_i hb <;> simp only at eq
  · exact Subtype.ext eq
  · exact (hb (bothGood b.2 (eq ▸ a.2 : Good G (flip i j b.1)))).elim
  · exact (ha (bothGood a.2 (eq.symm ▸ b.2 : Good G (flip i j a.1)))).elim
  · apply Subtype.ext
    ext x
    exact congrArg Fin.val ((Equiv.swap i j).injective (DFunLike.congr_fun eq x))

abbrev parts : Fin 2 → ℕ := fun _ => 2

def triangle (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => x.val < 3 ∧ y.val < 3

theorem triangleFree (n : ℕ) : Free (forest parts) (triangle n) := by
  constructor
  intro a
  let v (b c : Fin 2) : Σ b, Fin (parts b) := ⟨b, c⟩
  have edge (b : Fin 2) : (forest parts).Adj (v b 0) (v b 1) := by
    simp [forest, SimpleGraph.fromRel, v]
  have small (b c : Fin 2) : (a.1 (v b c)).val < 3 := by
    have e := a.2 (edge b)
    simp [triangle, SimpleGraph.fromRel] at e
    fin_cases c <;> tauto
  let emb : (Σ b : Fin 2, Fin (parts b)) → Fin 3 :=
    fun p => ⟨(a.1 p).val, small p.1 p.2⟩
  have inj : Function.Injective emb := by
    intro p q h
    exact a.1.injective (Fin.ext (congrArg (fun z : Fin 3 => z.val) h))
  have h := Fintype.card_le_of_injective emb inj
  simp [parts, Fintype.card_sigma] at h

theorem hasTriangle (n : ℕ) (hn : 3 ≤ n) : Nonempty (Copies K (triangle n)) := by
  refine ⟨⟨Fin.castLEEmb hn, ?_⟩⟩
  intro x y h
  change x ≠ y at h
  simp [triangle, SimpleGraph.fromRel, h, x.isLt, y.isLt]

theorem starAdj {n : ℕ} {x y : Fin n} (h : (candidate parts n).Adj x y) :
    x.val = 0 ∨ y.val = 0 := by
  have he : ¬ Odd (2 : ℕ) := by decide
  simpa [candidate, SimpleGraph.fromRel, parts, Fin.sum_univ_two, he] using h.2

theorem noTriangle (n : ℕ) : IsEmpty (Copies K (candidate parts n)) := by
  constructor
  intro a
  have h01 := starAdj (a.2 (x := 0) (y := 1) (by decide))
  have h02 := starAdj (a.2 (x := 0) (y := 2) (by decide))
  have h12 := starAdj (a.2 (x := 1) (y := 2) (by decide))
  have distinct (x y : Fin 3) (h : x ≠ y) : (a.1 x).val ≠ (a.1 y).val :=
    fun e => h (a.1.injective (Fin.ext e))
  have := distinct 0 1 (by decide)
  have := distinct 0 2 (by decide)
  have := distinct 1 2 (by decide)
  omega

end OMA.P_arxiv_2112_13202

open OMA.S_arxiv_2112_13202 OMA.P_arxiv_2112_13202 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_13202.main) := by
  intro claim
  obtain ⟨N, h⟩ := claim 3 K triangleShift 2 parts (by decide) (by decide) (by decide)
  let n := N + 3
  obtain ⟨embedding⟩ := (h n (by dsimp [n]; omega)).2.1 (triangle n) (triangleFree n)
  obtain ⟨a⟩ := hasTriangle n (by dsimp [n]; omega)
  exact (noTriangle n).false (embedding a)
