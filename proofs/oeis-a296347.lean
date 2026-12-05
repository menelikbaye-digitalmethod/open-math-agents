import OMAStatements.S_oeis_a296347
import Mathlib
open OMA.S_oeis_a296347
private theorem shell_step (s : ℕ) : shellStart (s+2) = shellStart (s+1) + 6*(s+1) := by
  unfold shellStart; simp only [show s+2-1 = s+1 from rfl, Nat.add_sub_cancel]; ring
private theorem ring_at (s o : ℕ) (ho : o < 6*(s+1)) : Nat.findGreatest
    (fun r => shellStart r ≤ shellStart (s+1) + o) (shellStart (s+1) + o) = s+1 := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => Nat.le_add_right _ _, ?_⟩
  · have : s+1 ≤ shellStart (s+1) := by
      unfold shellStart; simp only [Nat.add_sub_cancel]; nlinarith
    omega
  · intro n hn _ h
    have hn' : s+2 ≤ n := hn
    have : shellStart (s+2) ≤ shellStart n := by
      unfold shellStart
      exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hn')
        (Nat.sub_le_sub_right hn' 1)) 1
    have := shell_step s; omega
private theorem cell_bounds (i r : ℕ) (hr : Nat.findGreatest (fun r => shellStart r ≤ i) i = r) :
    -(r:ℤ) ≤ (spiral i).1 ∧ (spiral i).1 ≤ r ∧ -(r:ℤ) ≤ (spiral i).2 ∧ (spiral i).2 ≤ r ∧
    -(r:ℤ) ≤ (spiral i).1 + (spiral i).2 ∧ (spiral i).1 + (spiral i).2 ≤ r := by
  by_cases h0 : i = 0
  · subst h0; rw [Nat.findGreatest_zero] at hr; subst hr; simp [spiral]
  have P1 : shellStart 1 ≤ i := by
    show 1 ≤ i
    omega
  have h1 : 1 ≤ r := by rw [← hr]; exact Nat.le_findGreatest (by omega) P1
  have h2 : shellStart r ≤ i := by
    rw [← hr]
    exact Nat.findGreatest_spec (P := fun r => shellStart r ≤ i) (m := 1) (by omega) P1
  obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
  have h6 := Nat.mod_lt (i - shellStart (s+1)) (show 0 < s+1 by omega)
  simp only [spiral, if_neg h0, hr]
  generalize (i - shellStart (s+1)) % (s+1) = t at h6 ⊢
  split <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
private theorem axis_cell (s : ℕ) (b : Bool) : ∃ i,
    Nat.findGreatest (fun r => shellStart r ≤ i) i = s+1 ∧
    spiral i = (0, cond b ((s:ℤ)+1) (-((s:ℤ)+1))) := by
  have R : ∀ q < 6, Nat.findGreatest (fun r => shellStart r ≤ shellStart (s+1) + (s+(s+1)*q))
      (shellStart (s+1) + (s+(s+1)*q)) = s+1 := fun q hq => ring_at s _ (by
    have := Nat.mul_le_mul (le_refl (s+1)) (show q ≤ 5 by omega)
    omega)
  have h0 : ∀ q, shellStart (s+1) + (s+(s+1)*q) ≠ 0 := fun q => by unfold shellStart; omega
  have D : ∀ q, (s+(s+1)*q)/(s+1) = q := fun q => by
    rw [Nat.add_mul_div_left _ _ (show 0 < s+1 by omega),
      Nat.div_eq_of_lt (show s < s+1 by omega), Nat.zero_add]
  have M : ∀ q, (s+(s+1)*q) % (s+1) = s := fun q => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show s < s+1 by omega)]
  cases b
  · refine ⟨shellStart (s+1) + (s+(s+1)*4), R 4 (by omega), ?_⟩
    simp only [spiral, if_neg (h0 4), R 4 (by omega), Nat.add_sub_cancel_left, D, M]
    rw [Prod.ext_iff]; dsimp only [cond_false]; omega
  · refine ⟨shellStart (s+1) + (s+(s+1)*1), R 1 (by omega), ?_⟩
    simp only [spiral, if_neg (h0 1), R 1 (by omega), Nat.add_sub_cancel_left, D, M]
    rw [Prod.ext_iff]; dsimp only [cond_true]; omega
private theorem hex_sum (x y R : ℤ) (a : -R ≤ x) (b : x ≤ R) (c : -R ≤ y) (d : y ≤ R)
    (e : -R ≤ x+y) (f : x+y ≤ R) : |x| + |y| + |x+y| ≤ 2*R := by
  rcases abs_cases x with h|h <;> rcases abs_cases y with h'|h' <;>
    rcases abs_cases (x+y) with h''|h'' <;> omega
private theorem card_low (S : Finset ℤ) : (S.card : ℤ)^2 ≤ 4 * ∑ x ∈ S, |x| + S.card := by
  induction S using Finset.induction_on_max_value (fun x : ℤ => |x|)
  next => simp
  next b S hb hmax ih =>
    have h : insert b S ⊆ Finset.Icc (-|b|) |b| := by
      intro x hx
      rw [Finset.mem_Icc, ← abs_le]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact hmax x hx
    have c := Finset.card_le_card h
    rw [Finset.card_insert_of_notMem hb, Int.card_Icc] at c
    have : (S.card:ℤ) ≤ 2*|b| := by have := abs_nonneg b; omega
    rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb]; push_cast; nlinarith
theorem OMA.solution : type_of% @OMA.S_oeis_a296347.main := by
  show ∃ a : ℕ → ℕ, (∀ i, IsLeast {m | Eligible a i m} (a i)) ∧
    ∀ m : ℕ, ∃! i, OnAxis (spiral i) ∧ a i = m
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ i, a i = sInf {m | Eligible a i m} := by
    refine ⟨(wellFounded_lt (α := ℕ)).fix (C := fun _ => ℕ) (fun i (f : ∀ j, j < i → ℕ) =>
      sInf {m | ∀ j, ∀ h : j < i, Aligned (spiral i) (spiral j) → f j h ≠ m}), fun i => ?_⟩
    exact WellFounded.fix_eq _ _ i
  have hl : ∀ i, IsLeast {m | Eligible a i m} (a i) := by
    intro i; rw [ha i]
    refine ⟨Nat.sInf_mem ⟨(Finset.range i).sup a + 1, fun j hj _ h => ?_⟩,
      fun m hm => Nat.sInf_le hm⟩
    have := Finset.le_sup (f := a) (Finset.mem_range.2 hj); omega
  have g : ∀ i, Eligible a i (a i) := fun i => (hl i).1
  have ne : ∀ i j, Aligned (spiral i) (spiral j) → a i = a j → i = j := by
    intro i j h e
    rcases lt_trichotomy i j with c | c | c
    · exact absurd e (g j i c (by unfold Aligned at h ⊢; omega))
    · exact c
    · exact absurd e.symm (g i j c h)
  refine ⟨a, hl, fun m => existsUnique_of_exists_of_unique ?_
    (fun i j hi hj => ne i j (Or.inl (Eq.trans hi.1 (Eq.symm hj.1))) (hi.2.trans hj.2.symm))⟩
  by_contra hm
  have I0 : Set.InjOn a {i | OnAxis (spiral i) ∧ a i < m} :=
    fun i hi j hj e => ne i j (Or.inl (Eq.trans hi.1 (Eq.symm hj.1))) e
  have sub : a '' {i | OnAxis (spiral i) ∧ a i < m} ⊆ Set.Iio m :=
    Set.image_subset_iff.2 fun i hi => hi.2
  obtain ⟨N, hN⟩ := (Set.Finite.of_finite_image ((Set.finite_Iio m).subset sub) I0).bddAbove
  have block : ∀ i, OnAxis (spiral i) → N < i → ∃ j < i, a j = m ∧
      ((spiral j).2 = (spiral i).2 ∨ (spiral j).1 + (spiral j).2 = (spiral i).2) := by
    intro i hi hNi
    have h1 : m < a i := by
      rcases lt_trichotomy (a i) m with h|h|h
      · have := hN (show i ∈ {i | OnAxis (spiral i) ∧ a i < m} from ⟨hi, h⟩)
        omega
      · exact (hm ⟨i, hi, h⟩).elim
      · exact h
    have h2 : ¬ Eligible a i m := fun h => absurd ((hl i).2 h) (not_le.2 h1)
    simp only [Eligible, ne_eq, not_forall, not_not, exists_prop] at h2
    obtain ⟨j, hj, al, e⟩ := h2
    refine ⟨j, hj, e, ?_⟩
    rcases al with h|h|h
    · exact (hm ⟨j, Eq.trans (Eq.symm h) hi, e⟩).elim
    · exact Or.inl h.symm
    · unfold OnAxis at hi; right; omega
  have two : ∀ s, N ≤ s → ∀ b : Bool, ∃ c, a c = m ∧
      Nat.findGreatest (fun r => shellStart r ≤ c) c = s+1 ∧
      ((spiral c).2 = cond b ((s:ℤ)+1) (-((s:ℤ)+1)) ∨
        (spiral c).1 + (spiral c).2 = cond b ((s:ℤ)+1) (-((s:ℤ)+1))) := by
    intro s hs b
    obtain ⟨i, ri, si⟩ := axis_cell s b
    have : s+1 ≤ i := by
      have := Nat.findGreatest_le (P := fun r => shellStart r ≤ i) i
      omega
    obtain ⟨c, hc, ec, pc⟩ := block i (by simp [OnAxis, si]) (by omega)
    simp only [si] at pc
    refine ⟨c, ec, ?_, pc⟩
    have mc : Nat.findGreatest (fun r => shellStart r ≤ c) c ≤
        Nat.findGreatest (fun r => shellStart r ≤ i) i :=
      Nat.findGreatest_mono (fun r (hr : shellStart r ≤ c) => le_trans hr (le_of_lt hc))
        (le_of_lt hc)
    have B := cell_bounds c _ rfl
    cases b <;> simp only [cond_true, cond_false] at pc <;> omega
  choose e he using fun t : ℕ × Bool => two (N + t.1) (by omega) t.2
  have inj : ∀ t u, e t = e u → t = u := by
    rintro ⟨j, b⟩ ⟨l, b'⟩ h
    have h1 := (he (j,b)).2
    have h2 := (he (l,b')).2
    rw [← h] at h2
    dsimp only at h1 h2
    have hjl : j = l := by omega
    subst hjl
    have B := cell_bounds _ _ h1.1
    cases b <;> cases b' <;> first | rfl | (simp only [cond_true, cond_false] at h1 h2; omega)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 4*N+5 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Finset.range k ×ˢ (Finset.univ : Finset Bool) := ⟨_, rfl⟩
  have card : T.card = 2*k := by
    rw [hT, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool, mul_comm]
  have co : ∀ φ : ℤ × ℤ → ℤ, (∀ p q, φ p = φ q → Aligned p q) →
      ((2*k : ℕ):ℤ)^2 ≤ 4 * ∑ t ∈ T, |φ (spiral (e t))| + ((2*k : ℕ):ℤ) := by
    intro φ hφ
    have I : Set.InjOn (fun t => φ (spiral (e t))) T := fun t _ u _ h =>
      inj t u (ne (e t) (e u) (hφ (spiral (e t)) (spiral (e u)) h) ((he t).1.trans (he u).1.symm))
    have := card_low (T.image fun t => φ (spiral (e t)))
    rw [Finset.card_image_of_injOn I, Finset.sum_image I, card] at this
    exact this
  have X := co (fun p => p.1) (fun p q h => Or.inl h)
  have Y := co (fun p => p.2) (fun p q h => Or.inr (Or.inl h))
  have Z := co (fun p => p.1 + p.2) (fun p q h => Or.inr (Or.inr h))
  have U : ∑ t ∈ T, (|(spiral (e t)).1| + |(spiral (e t)).2| +
      |(spiral (e t)).1 + (spiral (e t)).2|) ≤ ∑ t ∈ T, 2*((N:ℤ)+t.1+1) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have B := cell_bounds (e t) _ (he t).2.1
    have h := hex_sum _ _ _ B.1 B.2.1 B.2.2.1 B.2.2.2.1 B.2.2.2.2.1 B.2.2.2.2.2
    push_cast at h; exact h
  have V : ∀ n : ℕ, ∑ j ∈ Finset.range n, (∑ _b : Bool, 2*((N:ℤ)+j+1))
      = 2*(n:ℤ)^2 + (4*N+2)*n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Fintype.sum_bool]; push_cast; ring
  have W : ∑ t ∈ T, 2*((N:ℤ)+t.1+1) = 2*(k:ℤ)^2 + (4*N+2)*k := by
    rw [hT, Finset.sum_product]; exact V k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, W] at U
  push_cast at X Y Z
  have hk1 : (k:ℤ) = 4*N+5 := by exact_mod_cast hk
  have hk2 : (k:ℤ)^2 = (4*N+5)*k := by rw [hk1]; ring
  have hk3 : (0:ℤ) < k := by omega
  nlinarith [X, Y, Z, U, hk2, hk3]
