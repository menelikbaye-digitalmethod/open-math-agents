import OMAStatements.S_mo_368509
import Mathlib

open OMA.S_mo_368509
open Set

private def core (b : ℕ) : Set (ℝ × ℝ) :=
  box b ∩ {p | p.1 ^ 2 ≤ p.2}

private def cut (i : ℕ) : Set (ℝ × ℝ) :=
  {p | 2 * (i : ℝ) * p.1 - (i : ℝ)^2 + 1/2 ≤ p.2}

private def body (b : ℕ) (s : Finset ℕ) := core b ∩ ⋂ i ∈ s, cut i

private theorem body_closed (b : ℕ) (s : Finset ℕ) : IsClosed (body b s) := by
  unfold body core box cut
  refine (isClosed_Icc.inter (isClosed_le (continuous_fst.pow 2) continuous_snd)).inter ?_
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_snd

private theorem body_convex (b : ℕ) (s : Finset ℕ) : Convex ℝ (body b s) := by
  unfold body core
  refine ((convex_Icc _ _).inter ?_).inter (convex_iInter fun i => convex_iInter fun _ => ?_)
  · intro x hx y hy a c ha hc hac
    change x.1 ^ 2 ≤ x.2 at hx
    change y.1 ^ 2 ≤ y.2 at hy
    change (a*x.1+c*y.1)^2 ≤ a*x.2+c*y.2
    have h := mul_nonneg (mul_nonneg ha hc) (sq_nonneg (x.1-y.1))
    have h₁ := mul_le_mul_of_nonneg_left hx ha
    have h₂ := mul_le_mul_of_nonneg_left hy hc
    have he : a*x.1^2+c*y.1^2-(a*x.1+c*y.1)^2 = a*c*(x.1-y.1)^2 := by
      linear_combination -(a*x.1^2+c*y.1^2) * hac
    linarith
  · intro x hx y hy a c ha hc hac
    change 2*(i:ℝ)*x.1-(i:ℝ)^2+1/2 ≤ x.2 at hx
    change 2*(i:ℝ)*y.1-(i:ℝ)^2+1/2 ≤ y.2 at hy
    change 2*(i:ℝ)*(a*x.1+c*y.1)-(i:ℝ)^2+1/2 ≤ a*x.2+c*y.2
    linear_combination a * hx + c * hy + ((i:ℝ)^2-1/2) * hac

private theorem body_box {b : ℕ} {s : Finset ℕ} : body b s ⊆ box b :=
  fun _ h => h.1.1

private theorem lattice_finite {K : Set (ℝ × ℝ)} {b : ℕ} (h : K ⊆ box b) :
    (lattice K).Finite := by
  let N : ℤ := 2^b
  refine ((Set.finite_Icc (a := (0:ℤ)) (b := N)).prod
    (Set.finite_Icc (a := (0:ℤ)) (b := N^2+1))).subset ?_
  intro z hz
  have hz' := h hz
  change ((0 : ℝ) ≤ z.1 ∧ (0 : ℝ) ≤ z.2) ∧ ((z.1 : ℝ) ≤ (2:ℝ)^b ∧ (z.2 : ℝ) ≤ ((2:ℝ)^b)^2+1) at hz'
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hz'
  change (0 ≤ z.1 ∧ z.1 ≤ N) ∧ (0 ≤ z.2 ∧ z.2 ≤ N^2+1)
  dsimp [N]
  exact ⟨⟨by exact_mod_cast h₁, by exact_mod_cast h₃⟩,
    ⟨by exact_mod_cast h₂, by exact_mod_cast h₄⟩⟩

private theorem query_bound {K : Set (ℝ × ℝ)} {L : ℕ → Set (ℝ × ℝ)}
    (hunique : ∀ p i j, (p ∈ K ↔ p ∈ L i) = False →
      (p ∈ K ↔ p ∈ L j) = False → i = j) (t : QueryTree) (s : Finset ℕ)
    (hd : ∀ i ∈ s, t.run K ≠ t.run (L i)) : s.card ≤ t.depth := by
  classical
  induction t generalizing s with
  | answer n =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => hd i hi rfl
    simp [he, QueryTree.depth]
  | query p y n ihy ihn =>
    let good := s.filter fun i => (p ∈ K ↔ p ∈ L i)
    let bad := s.filter fun i => ¬ (p ∈ K ↔ p ∈ L i)
    have hb : bad.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact hunique p i j (eq_false (Finset.mem_filter.mp hi).2)
        (eq_false (Finset.mem_filter.mp hj).2)
    have hg : good.card ≤ max y.depth n.depth := by
      by_cases hp : p ∈ K
      · apply le_trans (ihy good ?_) (le_max_left _ _)
        intro i hi
        obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hi
        simpa [QueryTree.run, hp, hm.mp hp] using hd i hi
      · apply le_trans (ihn good ?_) (le_max_right _ _)
        intro i hi
        obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hi
        have hl : p ∉ L i := fun h => hp (hm.mpr h)
        simpa [QueryTree.run, hp, hl] using hd i hi
    have hc : good.card + bad.card = s.card := Finset.card_filter_add_card_filter_not _
    simp only [QueryTree.depth]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_368509.main := by
  classical
  intro b t ht
  let s := Finset.range (2^b)
  let K := body b s
  let L := fun i => body b (s.erase i)
  have sub (i : ℕ) : K ⊆ L i := by
    intro p hp
    refine ⟨hp.1, mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
    exact mem_iInter.mp (mem_iInter.mp hp.2 j) (Finset.mem_of_mem_erase hj)
  have hu : ∀ p i j, (p ∈ K ↔ p ∈ L i) = False →
      (p ∈ K ↔ p ∈ L j) = False → i = j := by
    intro p i j hi hj
    by_contra hn
    have hi' : p ∈ L i := by
      by_contra h
      have he : p ∈ K ↔ p ∈ L i := ⟨fun hk => sub i hk, fun hl => (h hl).elim⟩
      simpa [he] using hi
    have hj' : p ∈ L j := by
      by_contra h
      have he : p ∈ K ↔ p ∈ L j := ⟨fun hk => sub j hk, fun hl => (h hl).elim⟩
      simpa [he] using hj
    have hk : p ∈ K := by
      refine ⟨hi'.1, mem_iInter.mpr fun k => mem_iInter.mpr fun hk => ?_⟩
      by_cases hki : k = i
      · exact mem_iInter.mp (mem_iInter.mp hj'.2 k) (Finset.mem_erase.mpr ⟨hki.trans_ne hn, hk⟩)
      · exact mem_iInter.mp (mem_iInter.mp hi'.2 k) (Finset.mem_erase.mpr ⟨hki, hk⟩)
    have he : p ∈ K ↔ p ∈ L i := ⟨fun _ => hi', fun _ => hk⟩
    simpa [he] using hi
  have hd : ∀ i ∈ s, t.run K ≠ t.run (L i) := by
    intro i hi
    rw [ht K (body_closed _ _) (body_convex _ _) body_box,
      ht (L i) (body_closed _ _) (body_convex _ _) body_box]
    apply ne_of_lt
    apply Set.ncard_lt_ncard _ (lattice_finite (K := L i) body_box)
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨fun z hz => sub i hz, ?_⟩
    intro he
    let z : ℤ × ℤ := (i, (i:ℤ)^2)
    have hz : z ∉ lattice K := by
      intro hz
      have hc := mem_iInter.mp (mem_iInter.mp hz.2 i) hi
      change 2*(i:ℝ)*((z.1:ℤ):ℝ)-(i:ℝ)^2+1/2 ≤ (z.2:ℝ) at hc
      dsimp [z] at hc
      push_cast at hc
      nlinarith
    apply hz
    rw [he]
    change ((z.1:ℝ),(z.2:ℝ)) ∈ L i
    push_cast [z]
    have hib : (i:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hin : (0:ℝ) ≤ i := Nat.cast_nonneg _
    refine ⟨⟨⟨⟨hin, sq_nonneg _⟩, ⟨hib, ?_⟩⟩, by change (i:ℝ)^2 ≤ (i:ℝ)^2; rfl⟩,
      mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
    · change (i:ℝ)^2 ≤ ((2:ℝ)^b)^2+1
      nlinarith [mul_nonneg (sub_nonneg.mpr hib) (add_nonneg (show (0:ℝ) ≤ 2^b by positivity) hin)]
    · have hne := (Finset.mem_erase.mp hj).1
      have hab : (j:ℝ)+1 ≤ i ∨ (i:ℝ)+1 ≤ j := by
        rcases lt_or_gt_of_ne hne with h | h
        · left; exact_mod_cast (Nat.succ_le_of_lt h)
        · right; exact_mod_cast (Nat.succ_le_of_lt h)
      change 2*(j:ℝ)*(i:ℝ)-(j:ℝ)^2+1/2 ≤ (i:ℝ)^2
      rcases hab with h | h
      · nlinarith [mul_nonneg (show 0 ≤ (i:ℝ)-j-1 by linarith) (show 0 ≤ (i:ℝ)-j+1 by linarith)]
      · nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-i-1 by linarith) (show 0 ≤ (j:ℝ)-i+1 by linarith)]
  simpa [s] using query_bound hu t s hd
