import OMAStatements.S_mo_333090
import Mathlib

-- Problem: mo-333090 (MathOverflow 333090): moduli M possessing an irrational x > 0 all of whose
-- base-k prefixes are coprime to M are exactly those satisfying the branching condition.
-- Forward: the residues of the prefixes walk the edge graph; some vertex s recurs infinitely
-- often. Without branching, two visits n < m of s force equal digits forever after, so
-- a(m+j) - a(n+j) = k^j (a(m) - a(n)), whence (k^m - k^n) x = a(m) - a(n) and x is rational.
-- Backward: extract cycle words A (first digit d) and B (first digit e) at s, form the equal
-- length cycles A ++ B and B ++ A, and use block i = A ++ B exactly when i is a perfect square.
-- The digit sequence contains infinitely many digits below k - 1, so the prefixes are exact
-- floors of the limit x, and a rational x would make the block pattern eventually periodic.

namespace OMA.P_mo_333090

open OMA.S_mo_333090

/-- Append the digits of a word to a number, base k. -/
def run (k : ℕ) : ℕ → List ℕ → ℕ
  | a, [] => a
  | a, d :: w => run k (k * a + d) w

/-- All digits are below k and every nonempty prefix leads to a number coprime to M. -/
def good (k M : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, d :: w => d < k ∧ (k * a + d).Coprime M ∧ good k M (k * a + d) w

theorem run_append (k : ℕ) (w1 w2 : List ℕ) :
    ∀ a, run k a (w1 ++ w2) = run k (run k a w1) w2 := by
  induction w1 with
  | nil => intro a; rfl
  | cons d w ih => intro a; simp only [List.cons_append, run]; exact ih _

theorem good_append (k M : ℕ) (w1 w2 : List ℕ) :
    ∀ a, good k M a w1 → good k M (run k a w1) w2 → good k M a (w1 ++ w2) := by
  induction w1 with
  | nil => intro a _ h; exact h
  | cons d w ih =>
    intro a h1 h2
    simp only [List.cons_append, good, run] at *
    exact ⟨h1.1, h1.2.1, ih _ h1.2.2 h2⟩

theorem coprime_congr {M a b : ℕ} (h : a ≡ b [MOD M]) (ha : a.Coprime M) : b.Coprime M := by
  rw [Nat.Coprime, ← h.gcd_eq]
  exact ha

theorem step_congr {k M a b : ℕ} (d : ℕ) (h : a ≡ b [MOD M]) :
    k * a + d ≡ k * b + d [MOD M] :=
  (h.mul_left k).add_right d

theorem good_congr (k M : ℕ) (w : List ℕ) :
    ∀ a b, a ≡ b [MOD M] → good k M a w →
      good k M b w ∧ run k a w ≡ run k b w [MOD M] := by
  induction w with
  | nil => intro a b h _; exact ⟨trivial, h⟩
  | cons d w ih =>
    intro a b h hg
    simp only [good, run] at *
    have h' : k * a + d ≡ k * b + d [MOD M] := step_congr d h
    obtain ⟨g1, g2⟩ := ih _ _ h' hg.2.2
    exact ⟨⟨hg.1, coprime_congr h' hg.2.1, g1⟩, g2⟩

theorem good_lt (k M : ℕ) (w : List ℕ) : ∀ a, good k M a w → ∀ x ∈ w, x < k := by
  induction w with
  | nil => intro a _ x hx; simp at hx
  | cons d w ih =>
    intro a hg x hx
    simp only [good] at hg
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hg.1
    · exact ih _ hg.2.2 x hx

theorem good_take (k M : ℕ) (w : List ℕ) :
    ∀ a t, good k M a w → 0 < t → t ≤ w.length → (run k a (w.take t)).Coprime M := by
  induction w with
  | nil => intro a t _ h1 h2; simp at h2; omega
  | cons d w ih =>
    intro a t hg h1 h2
    simp only [good] at hg
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [List.take_succ_cons, run]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa [run] using hg.2.1
    · exact ih _ t hg.2.2 ht (by simpa using h2)

theorem exists_word (k M : ℕ) (u s : Fin M) (h : reaches k M u s) :
    ∃ w, good k M u.val w ∧ run k u.val w % M = s.val := by
  classical
  let S : Finset (Fin M) :=
    Finset.univ.filter (fun t => ∃ w, good k M u.val w ∧ run k u.val w % M = t.val)
  have hs : s ∈ S := by
    apply h S
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨[], trivial, Nat.mod_eq_of_lt u.isLt⟩
    · intro t ht d v hed
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨w, hw1, hw2⟩ := ht
      obtain ⟨_, hv, hmod⟩ := hed
      have ht' : t.val ≡ run k u.val w [MOD M] := by
        rw [← hw2]; exact Nat.mod_modEq _ _
      have hc : k * t.val + d.val ≡ k * run k u.val w + d.val [MOD M] := step_congr d.val ht'
      have hv' : v.val ≡ k * t.val + d.val [MOD M] := by
        rw [← hmod]; exact Nat.mod_modEq _ _
      refine ⟨w ++ [d.val], good_append k M w [d.val] _ hw1 ?_, ?_⟩
      · simp only [good, and_true]
        exact ⟨d.isLt, coprime_congr hc (coprime_congr hv' hv)⟩
      · rw [run_append]
        simp only [run]
        rw [← hmod]
        exact hc.symm
  simpa [S] using hs

/-- Digit sequence obtained by concatenating blocks of common length L. -/
def dig (L : ℕ) (W : ℕ → List ℕ) (n : ℕ) : ℕ := (W (n / L)).getD (n % L) 0

/-- The numbers obtained by appending the digits one at a time. -/
def seq (k a0 : ℕ) (dg : ℕ → ℕ) : ℕ → ℕ
  | 0 => a0
  | n + 1 => k * seq k a0 dg n + dg n

theorem dig_eq (L : ℕ) (W : ℕ → List ℕ) (hL : ∀ i, (W i).length = L) (i t : ℕ) (ht : t < L) :
    dig L W (i * L + t) = (W i)[t]'(by rw [hL]; exact ht) := by
  unfold dig
  have h1 : (i * L + t) / L = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  have h2 : (i * L + t) % L = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [h2, h1]
  exact List.getD_eq_getElem _ _ _

theorem seq_run (k a0 L : ℕ) (W : ℕ → List ℕ) (hL : ∀ i, (W i).length = L) (i : ℕ) :
    ∀ t, t ≤ L → seq k a0 (dig L W) (i * L + t)
      = run k (seq k a0 (dig L W) (i * L)) ((W i).take t) := by
  intro t
  induction t with
  | zero => intro _; simp [run]
  | succ t ih =>
    intro ht
    have ht' : t < (W i).length := by rw [hL]; omega
    rw [← Nat.add_assoc, seq, ih (by omega), dig_eq L W hL i t (by omega),
      List.take_succ_eq_append_getElem ht', run_append]
    simp [run]

theorem seq_block (k M a0 L s : ℕ) (W : ℕ → List ℕ) (hL : ∀ i, (W i).length = L)
    (hW : ∀ i, good k M s (W i) ∧ run k s (W i) ≡ s [MOD M]) (h0 : a0 ≡ s [MOD M]) :
    ∀ i, seq k a0 (dig L W) (i * L) ≡ s [MOD M] := by
  intro i
  induction i with
  | zero => simpa [seq] using h0
  | succ i ih =>
    have h := seq_run k a0 L W hL i L le_rfl
    rw [Nat.succ_mul, h, List.take_of_length_le (by rw [hL])]
    exact ((good_congr k M (W i) _ _ ih.symm (hW i).1).2.symm).trans (hW i).2

theorem seq_coprime (k M a0 L s : ℕ) (W : ℕ → List ℕ) (hL : ∀ i, (W i).length = L)
    (hW : ∀ i, good k M s (W i) ∧ run k s (W i) ≡ s [MOD M]) (h0 : a0 ≡ s [MOD M])
    (hLpos : 0 < L) : ∀ n, 0 < n → (seq k a0 (dig L W) n).Coprime M := by
  intro n hn
  obtain ⟨i, t, ht1, ht2, rfl⟩ : ∃ i t, 0 < t ∧ t ≤ L ∧ n = i * L + t := by
    refine ⟨(n - 1) / L, (n - 1) % L + 1, by omega, ?_, ?_⟩
    · have := Nat.mod_lt (n - 1) hLpos; omega
    · have := Nat.div_add_mod' (n - 1) L; omega
  rw [seq_run k a0 L W hL i t ht2]
  exact good_take k M (W i) _ t
    (good_congr k M (W i) _ _ (seq_block k M a0 L s W hL hW h0 i).symm (hW i).1).1 ht1
    (by rw [hL]; exact ht2)

theorem dig_lt (k M L s : ℕ) (W : ℕ → List ℕ) (hL : ∀ i, (W i).length = L)
    (hW : ∀ i, good k M s (W i) ∧ run k s (W i) ≡ s [MOD M]) (hLpos : 0 < L) (n : ℕ) :
    dig L W n < k := by
  have h := dig_eq L W hL (n / L) (n % L) (Nat.mod_lt n hLpos)
  rw [Nat.div_add_mod'] at h
  rw [h]
  exact good_lt k M (W _) s (hW _).1 _ (List.getElem_mem _)

theorem real_part (k : ℕ) (hk : 2 ≤ k) (a dg : ℕ → ℕ)
    (hrec : ∀ n, a (n + 1) = k * a n + dg n) (hdig : ∀ n, dg n < k)
    (hinf : ∀ N, ∃ n, N ≤ n ∧ dg n + 1 < k) :
    ∃ x : ℝ, ∀ n, (a n : ℝ) ≤ (k : ℝ) ^ n * x ∧ (k : ℝ) ^ n * x < a n + 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkp : ∀ n, (0 : ℝ) < (k : ℝ) ^ n := fun n => pow_pos hk0 n
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℝ, ∀ n, b n = a n / (k : ℝ) ^ n := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℕ → ℝ, ∀ n, u n = (a n + 1) / (k : ℝ) ^ n := ⟨_, fun _ => rfl⟩
  have hb : Monotone b := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hbdef, hbdef, div_le_div_iff₀ (hkp n) (hkp (n + 1)), hrec, pow_succ]
    push_cast
    have h : (0 : ℝ) ≤ dg n := Nat.cast_nonneg _
    nlinarith [hkp n, mul_nonneg h (hkp n).le]
  have hu : Antitone u := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hudef, hudef, div_le_div_iff₀ (hkp (n + 1)) (hkp n), hrec, pow_succ]
    push_cast
    have h : (dg n : ℝ) + 1 ≤ k := by exact_mod_cast hdig n
    nlinarith [hkp n, mul_le_mul_of_nonneg_right h (hkp n).le]
  have hu' : ∀ n, dg n + 1 < k → u (n + 1) < u n := by
    intro n hn
    rw [hudef, hudef, div_lt_div_iff₀ (hkp (n + 1)) (hkp n), hrec, pow_succ]
    push_cast
    have h : (dg n : ℝ) + 1 < k := by exact_mod_cast hn
    nlinarith [hkp n, mul_lt_mul_of_pos_right h (hkp n)]
  have hbu : ∀ n m, b n ≤ u m := by
    intro n m
    have h1 : b n ≤ b (max n m) := hb (le_max_left _ _)
    have h2 : b (max n m) ≤ u (max n m) := by
      rw [hbdef, hudef]
      exact div_le_div_of_nonneg_right (by linarith) (hkp _).le
    have h3 : u (max n m) ≤ u m := hu (le_max_right _ _)
    linarith
  have hbdd : BddAbove (Set.range b) := ⟨u 0, by rintro _ ⟨n, rfl⟩; exact hbu n 0⟩
  refine ⟨⨆ n, b n, fun n => ⟨?_, ?_⟩⟩
  · have h := le_ciSup hbdd n
    have e : (a n : ℝ) = (k : ℝ) ^ n * b n := by
      rw [hbdef]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h (hkp n).le
  · obtain ⟨m, hm1, hm2⟩ := hinf n
    have h1 : (⨆ n, b n) ≤ u (m + 1) := ciSup_le (fun i => hbu i (m + 1))
    have h2 : u (m + 1) < u m := hu' m hm2
    have h3 : u m ≤ u n := hu hm1
    have e : (a n : ℝ) + 1 = (k : ℝ) ^ n * u n := by
      rw [hudef]; field_simp
    rw [e]
    exact mul_lt_mul_of_pos_left (by linarith) (hkp n)

theorem periodic_of_rat (k : ℕ) (a dg : ℕ → ℕ)
    (hrec : ∀ n, a (n + 1) = k * a n + dg n) (x : ℝ)
    (hx : ∀ n, (a n : ℝ) ≤ (k : ℝ) ^ n * x ∧ (k : ℝ) ^ n * x < a n + 1)
    (q : ℚ) (hq : (q : ℝ) = x) (L : ℕ) :
    ∃ i j, i < j ∧ ∀ t, dg (i * L + t) = dg (j * L + t) := by
  have hQ : 0 < q.den := q.den_pos
  have hQr : (0 : ℝ) < q.den := by exact_mod_cast hQ
  have hxQ : x * (q.den : ℝ) = (q.num : ℝ) := by
    rw [← hq]
    exact_mod_cast Rat.mul_den_eq_num q
  obtain ⟨r, hrdef⟩ : ∃ r : ℕ → ℤ, ∀ n, r n = (k : ℤ) ^ n * q.num - a n * q.den :=
    ⟨_, fun _ => rfl⟩
  have hr : ∀ n, (r n : ℝ) = ((k : ℝ) ^ n * x - a n) * q.den := by
    intro n
    rw [hrdef]
    push_cast
    rw [← hxQ]
    ring
  have hr0 : ∀ n, 0 ≤ r n := by
    intro n
    have h : (0 : ℝ) ≤ r n := by
      rw [hr]
      exact mul_nonneg (by linarith [(hx n).1]) hQr.le
    exact_mod_cast h
  have hr1 : ∀ n, r n < q.den := by
    intro n
    have h : (r n : ℝ) < q.den := by
      rw [hr]
      nlinarith [(hx n).2]
    exact_mod_cast h
  have hrs : ∀ n, r (n + 1) = k * r n - dg n * q.den := by
    intro n
    rw [hrdef, hrdef, hrec, pow_succ]
    push_cast
    ring
  have hQz : (0 : ℤ) < q.den := by exact_mod_cast hQ
  have hstep : ∀ n m, r n = r m → dg n = dg m ∧ r (n + 1) = r (m + 1) := by
    intro n m h
    have e1 := hrs n
    have e2 := hrs m
    have a1 := hr0 (n + 1)
    have a2 := hr1 (n + 1)
    have b1 := hr0 (m + 1)
    have b2 := hr1 (m + 1)
    rw [e1] at a1 a2
    rw [e2] at b1 b2
    rw [h] at a1 a2
    have hd : dg n = dg m := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have h' : (dg n : ℤ) + 1 ≤ dg m := by exact_mod_cast hlt
        nlinarith [mul_le_mul_of_nonneg_right h' hQz.le]
      · have h' : (dg m : ℤ) + 1 ≤ dg n := by exact_mod_cast hlt
        nlinarith [mul_le_mul_of_nonneg_right h' hQz.le]
    exact ⟨hd, by rw [e1, e2, h, hd]⟩
  let f : ℕ → Fin q.den := fun i =>
    ⟨(r (i * L)).toNat, by have h1 := hr0 (i * L); have h2 := hr1 (i * L); omega⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hrij : r (i * L) = r (j * L) := by
    have h := congrArg Fin.val hf
    simp only [f] at h
    have h1 := hr0 (i * L)
    have h2 := hr0 (j * L)
    omega
  have key : ∀ i j, r (i * L) = r (j * L) → ∀ t, r (i * L + t) = r (j * L + t) := by
    intro i j h t
    induction t with
    | zero => exact h
    | succ t ih => exact (hstep _ _ ih).2
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, fun t => (hstep _ _ (key i j hrij t)).1⟩
  · exact ⟨j, i, h, fun t => (hstep _ _ (key j i hrij.symm t)).1⟩

theorem not_sq (m P : ℕ) (h1 : 0 < P) (h2 : P ≤ 2 * m) : ¬ IsSquare (m * m + P) := by
  rintro ⟨r, hr⟩
  have h3 : m < r := by
    by_contra h'
    have h := Nat.le_of_not_lt h'
    nlinarith [Nat.mul_le_mul h h]
  have h4 : r < m + 1 := by
    by_contra h'
    have h := Nat.le_of_not_lt h'
    nlinarith [Nat.mul_le_mul h h]
  omega

theorem backward (k M : ℕ) (hk : 2 ≤ k) (hM : 0 < M) (hb : branching k M) :
    ∃ x : ℝ, 0 < x ∧ Irrational x ∧ ∀ n : ℕ, 0 < n → (⌊(k : ℝ) ^ n * x⌋₊).Coprime M := by
  obtain ⟨s, u, v, d, e, hde, hsu, hus, hsv, hvs⟩ := hb
  obtain ⟨wA, gA, rA⟩ := exists_word k M u s hus
  obtain ⟨wB, gB, rB⟩ := exists_word k M v s hvs
  have cyc : ∀ (d : Fin k) (u : Fin M) (w : List ℕ), edge k M s d u → good k M u.val w →
      run k u.val w % M = s.val →
      good k M s.val (d.val :: w) ∧ run k s.val (d.val :: w) ≡ s.val [MOD M] := by
    intro d u w hed g r
    obtain ⟨_, hu, hmod⟩ := hed
    have hc : u.val ≡ k * s.val + d.val [MOD M] := by
      rw [← hmod]; exact Nat.mod_modEq _ _
    obtain ⟨g', r'⟩ := good_congr k M w _ _ hc g
    refine ⟨⟨d.isLt, coprime_congr hc hu, g'⟩, ?_⟩
    have hrs : run k u.val w ≡ s.val [MOD M] := by
      have h := Nat.mod_modEq (run k u.val w) M
      rw [r] at h
      exact h.symm
    exact r'.symm.trans hrs
  have cat : ∀ w1 w2 : List ℕ,
      (good k M s.val w1 ∧ run k s.val w1 ≡ s.val [MOD M]) →
      (good k M s.val w2 ∧ run k s.val w2 ≡ s.val [MOD M]) →
      good k M s.val (w1 ++ w2) ∧ run k s.val (w1 ++ w2) ≡ s.val [MOD M] := by
    intro w1 w2 h1 h2
    obtain ⟨g, r⟩ := good_congr k M w2 _ _ h1.2.symm h2.1
    exact ⟨good_append k M w1 w2 _ h1.1 g, by rw [run_append]; exact r.symm.trans h2.2⟩
  have hA := cyc d u wA hsu gA rA
  have hB := cyc e v wB hsv gB rB
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → List ℕ, ∀ i, W i =
      if IsSquare i then (d.val :: wA) ++ (e.val :: wB) else (e.val :: wB) ++ (d.val :: wA) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = (wA.length + 1) + (wB.length + 1) := ⟨_, rfl⟩
  have hL : ∀ i, (W i).length = L := by
    intro i
    rw [hWdef, hLdef]
    split_ifs <;> simp <;> omega
  have hLpos : 0 < L := by omega
  have hW : ∀ i, good k M s.val (W i) ∧ run k s.val (W i) ≡ s.val [MOD M] := by
    intro i
    rw [hWdef]
    split_ifs
    · exact cat _ _ hA hB
    · exact cat _ _ hB hA
  have h0 : s.val + M ≡ s.val [MOD M] := by simp [Nat.ModEq]
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → ℕ, a = seq k (s.val + M) (dig L W) := ⟨_, rfl⟩
  have hrec : ∀ n, a (n + 1) = k * a n + dig L W n := by
    intro n; rw [hadef]; rfl
  have hdl : ∀ n, dig L W n < k := dig_lt k M L s.val W hL hW hLpos
  have hhead1 : ∀ i, IsSquare i → dig L W (i * L) = d.val := by
    intro i hi
    have h := dig_eq L W hL i 0 hLpos
    rw [Nat.add_zero] at h
    rw [h]
    simp [hWdef, hi]
  have hhead2 : ∀ i, ¬ IsSquare i → dig L W (i * L) = e.val := by
    intro i hi
    have h := dig_eq L W hL i 0 hLpos
    rw [Nat.add_zero] at h
    rw [h]
    simp [hWdef, hi]
  have hdeval : d.val ≠ e.val := fun h => hde (Fin.ext h)
  have hinf : ∀ N, ∃ n, N ≤ n ∧ dig L W n + 1 < k := by
    intro N
    have h1 := hhead1 ((N + 1) * (N + 1)) ⟨N + 1, rfl⟩
    have h2 := hhead2 ((N + 1) * (N + 1) + 1) (not_sq (N + 1) 1 (by omega) (by omega))
    have b1 : N ≤ (N + 1) * (N + 1) * L := by nlinarith
    have b2 : N ≤ ((N + 1) * (N + 1) + 1) * L := by nlinarith
    by_cases hd : d.val + 1 < k
    · exact ⟨_, b1, by rw [h1]; exact hd⟩
    · refine ⟨_, b2, ?_⟩
      rw [h2]
      have hd1 := d.isLt
      have he1 := e.isLt
      omega
  obtain ⟨x, hx⟩ := real_part k hk a (dig L W) hrec hdl hinf
  have hfloor : ∀ n, ⌊(k : ℝ) ^ n * x⌋₊ = a n := by
    intro n
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) (hx n).1)]
    exact hx n
  refine ⟨x, ?_, ?_, ?_⟩
  · have h := (hx 0).1
    rw [pow_zero, one_mul] at h
    have h1 : (1 : ℝ) ≤ a 0 := by
      have h2 : 1 ≤ a 0 := by
        rw [hadef]
        show 1 ≤ s.val + M
        omega
      exact_mod_cast h2
    linarith
  · rintro ⟨q, hq⟩
    obtain ⟨i, j, hij, hper⟩ := periodic_of_rat k a (dig L W) hrec x hx q hq L
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = i + j := ⟨_, rfl⟩
    have h1 := hhead1 (m * m) ⟨m, rfl⟩
    have h2 := hhead2 (m * m + (j - i)) (not_sq m (j - i) (by omega) (by omega))
    have hmi : i ≤ m * m := by
      rw [hm]; nlinarith
    have e1 : i * L + (m * m - i) * L = m * m * L := by
      rw [← Nat.add_mul]; congr 1; omega
    have e2 : j * L + (m * m - i) * L = (m * m + (j - i)) * L := by
      rw [← Nat.add_mul]; congr 1; omega
    have h := hper ((m * m - i) * L)
    rw [e1, e2, h1, h2] at h
    exact hdeval h
  · intro n hn
    rw [hfloor, hadef]
    exact seq_coprime k M (s.val + M) L s.val W hL hW h0 hLpos n hn

theorem floor_step (k : ℕ) (hk : 0 < k) (y : ℝ) (hy : 0 ≤ y) :
    k * ⌊y⌋₊ ≤ ⌊(k : ℝ) * y⌋₊ ∧ ⌊(k : ℝ) * y⌋₊ < k * ⌊y⌋₊ + k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hy) hk0.le
  · rw [Nat.floor_lt (mul_nonneg hk0.le hy)]
    push_cast
    nlinarith [Nat.lt_floor_add_one y]

theorem forward (k M : ℕ) (hk : 2 ≤ k) (hM : 0 < M) (x : ℝ) (hx0 : 0 < x)
    (hirr : Irrational x)
    (hcop : ∀ n : ℕ, 0 < n → (⌊(k : ℝ) ^ n * x⌋₊).Coprime M) : branching k M := by
  by_contra hnb
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = ⌊(k : ℝ) ^ n * x⌋₊ := ⟨_, fun _ => rfl⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hpos : ∀ n, (0 : ℝ) ≤ (k : ℝ) ^ n * x := fun n => mul_nonneg (pow_pos hk0 n).le hx0.le
  have hstep : ∀ n, k * a n ≤ a (n + 1) ∧ a (n + 1) < k * a n + k := by
    intro n
    have h := floor_step k (by omega) ((k : ℝ) ^ n * x) (hpos n)
    have e : (k : ℝ) ^ (n + 1) * x = k * ((k : ℝ) ^ n * x) := by ring
    rw [ha, ha, e]
    exact h
  have hbd : ∀ n, (a n : ℝ) ≤ (k : ℝ) ^ n * x ∧ (k : ℝ) ^ n * x < a n + 1 := by
    intro n
    rw [ha]
    exact ⟨Nat.floor_le (hpos n), Nat.lt_floor_add_one _⟩
  have hc : ∀ n, 0 < n → (a n).Coprime M := by
    intro n hn
    rw [ha]
    exact hcop n hn
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Fin M, ∀ n, (V n).val = a n % M :=
    ⟨fun n => ⟨a n % M, Nat.mod_lt _ hM⟩, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Fin k, ∀ n, (D n).val = a (n + 1) - k * a n :=
    ⟨fun n => ⟨a (n + 1) - k * a n, by have h := hstep n; omega⟩, fun _ => rfl⟩
  have hedge : ∀ n, 0 < n → edge k M (V n) (D n) (V (n + 1)) := by
    intro n hn
    refine ⟨?_, ?_, ?_⟩
    · rw [hV]
      exact coprime_congr (Nat.mod_modEq _ _).symm (hc n hn)
    · rw [hV]
      exact coprime_congr (Nat.mod_modEq _ _).symm (hc (n + 1) (by omega))
    · rw [hV, hV, hD]
      have h1 : k * (a n % M) + (a (n + 1) - k * a n) ≡ k * a n + (a (n + 1) - k * a n) [MOD M] :=
        step_congr _ (Nat.mod_modEq _ _)
      have h2 : k * a n + (a (n + 1) - k * a n) = a (n + 1) := by
        have h := hstep n
        omega
      rw [h2] at h1
      exact h1
  have hreach : ∀ i, 0 < i → ∀ j, i ≤ j → reaches k M (V i) (V j) := by
    intro i hi j hij S hS hcl
    induction j, hij using Nat.le_induction with
    | base => exact hS
    | succ j hj ih => exact hcl _ ih _ _ (hedge j (by omega))
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber (fun n => V (n + 1))
  have hrec : ∀ B, ∃ p, B < p ∧ V p = s := by
    intro B
    obtain ⟨p, hp, hBp⟩ := (Set.infinite_coe_iff.mp hs).exists_gt B
    exact ⟨p + 1, by omega, hp⟩
  obtain ⟨n, hn0, hns⟩ := hrec 0
  obtain ⟨m, hnm, hms⟩ := hrec n
  have key : ∀ j, (a (m + j) : ℤ) - a (n + j) = (k : ℤ) ^ j * (a m - a n)
      ∧ V (n + j) = V (m + j) := by
    intro j
    induction j with
    | zero => exact ⟨by simp, by rw [Nat.add_zero, Nat.add_zero, hns, hms]⟩
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hDeq : D (n + j) = D (m + j) := by
        by_contra hne
        apply hnb
        obtain ⟨p, hp1, hp2⟩ := hrec (m + j + 1)
        have e1 := hedge (n + j) (by omega)
        have r1 := hreach (n + j + 1) (by omega) (m + j) (by omega)
        rw [← ih2] at r1
        have e2 := hedge (m + j) (by omega)
        rw [← ih2] at e2
        have ra := hreach (m + j + 1) (by omega) p (by omega)
        rw [hp2, ← hns] at ra
        have rb := hreach n hn0 (n + j) (by omega)
        have r2 : reaches k M (V (m + j + 1)) (V (n + j)) :=
          fun S hS hcl => rb S (ra S hS hcl) hcl
        exact ⟨V (n + j), V (n + j + 1), V (m + j + 1), D (n + j), D (m + j), hne,
          e1, r1, e2, r2⟩
      have hDv : a (n + j + 1) - k * a (n + j) = a (m + j + 1) - k * a (m + j) := by
        have h := congrArg Fin.val hDeq
        rw [hD, hD] at h
        exact h
      have s1 := hstep (n + j)
      have s2 := hstep (m + j)
      have hz : (a (m + j + 1) : ℤ) - a (n + j + 1) = k * ((a (m + j) : ℤ) - a (n + j)) := by
        have h : a (m + j + 1) + k * a (n + j) = a (n + j + 1) + k * a (m + j) := by omega
        have h' : (a (m + j + 1) : ℤ) + k * a (n + j) = a (n + j + 1) + k * a (m + j) := by
          exact_mod_cast h
        linarith
      constructor
      · rw [← Nat.add_assoc, ← Nat.add_assoc, hz, ih1, pow_succ]
        ring
      · have hmod : a (n + j) ≡ a (m + j) [MOD M] := by
          have h := congrArg Fin.val ih2
          rw [hV, hV] at h
          exact h
        have f1 : k * a (n + j) + (a (n + j + 1) - k * a (n + j)) = a (n + j + 1) := by omega
        have f2 : k * a (m + j) + (a (n + j + 1) - k * a (n + j)) = a (m + j + 1) := by omega
        have h : k * a (n + j) + (a (n + j + 1) - k * a (n + j))
            ≡ k * a (m + j) + (a (n + j + 1) - k * a (n + j)) [MOD M] := step_congr _ hmod
        rw [f1, f2] at h
        apply Fin.ext
        rw [← Nat.add_assoc, ← Nat.add_assoc, hV, hV]
        exact h
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ((k : ℝ) ^ m - (k : ℝ) ^ n) * x - ((a m : ℝ) - a n) :=
    ⟨_, rfl⟩
  have hcj : ∀ j, |c| * (k : ℝ) ^ j < 1 := by
    intro j
    have h1 := hbd (m + j)
    have h2 := hbd (n + j)
    have h3 : (a (m + j) : ℝ) - a (n + j) = (k : ℝ) ^ j * (a m - a n) := by
      exact_mod_cast (key j).1
    have h4 : c * (k : ℝ) ^ j
        = ((k : ℝ) ^ (m + j) * x - a (m + j)) - ((k : ℝ) ^ (n + j) * x - a (n + j)) := by
      rw [hcdef, pow_add, pow_add]
      linear_combination h3
    have h5 : |c| * (k : ℝ) ^ j = |c * (k : ℝ) ^ j| := by
      rw [abs_mul, abs_of_pos (pow_pos hk0 j)]
    rw [h5, h4, abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hc0 : c = 0 := by
    by_contra hne
    have hcpos : 0 < |c| := abs_pos.mpr hne
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / |c|) hk1
    have h := hcj j
    rw [div_lt_iff₀ hcpos] at hj
    linarith [mul_comm |c| ((k : ℝ) ^ j)]
  have hlt : (k : ℤ) ^ n < (k : ℤ) ^ m :=
    pow_lt_pow_right₀ (by exact_mod_cast (show 1 < k by omega)) hnm
  have hirr2 : Irrational ((((k : ℤ) ^ m - (k : ℤ) ^ n : ℤ) : ℝ) * x) :=
    hirr.intCast_mul (by omega)
  apply hirr2.ne_int ((a m : ℤ) - a n)
  push_cast
  rw [hcdef] at hc0
  linarith

end OMA.P_mo_333090

theorem OMA.solution : type_of% @OMA.S_mo_333090.main := by
  intro k M hk _ hM
  constructor
  · rintro ⟨x, hx0, hirr, hcop⟩
    exact OMA.P_mo_333090.forward k M (by omega) hM x hx0 hirr hcop
  · exact OMA.P_mo_333090.backward k M (by omega) hM
