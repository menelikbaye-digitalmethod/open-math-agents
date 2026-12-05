import OMAStatements.S_oeis_a285601
import Mathlib

namespace OMA.S_oeis_a285601

section Generic

def Phi (c : ℕ → ℝ) (w : List ℕ) : ℝ := (w.map c).sum

lemma Phi_cons (c : ℕ → ℝ) (a : ℕ) (w : List ℕ) : Phi c (a :: w) = c a + Phi c w := by
  simp [Phi]
lemma Phi_append (c : ℕ → ℝ) (u v : List ℕ) : Phi c (u ++ v) = Phi c u + Phi c v := by
  simp [Phi]

lemma Phi_flatMap (τ : ℕ → List ℕ) (c : ℕ → ℝ) (κ : ℝ) (h : ∀ x, x ≤ 1 → Phi c (τ x) = κ * c x)
    (w : List ℕ) (hw : ∀ x ∈ w, x ≤ 1) : Phi c (w.flatMap τ) = κ * Phi c w := by
  induction w with
  | nil => simp [Phi]
  | cons a w ih =>
    simp only [List.forall_mem_cons] at hw
    rw [List.flatMap_cons, Phi_append, h a hw.1, ih hw.2, Phi_cons, mul_add]

def cE (t : ℕ) (β : ℝ) (x : ℕ) : ℝ := (if x = t then 1 else 0) - β

lemma Phi_cE (t : ℕ) (β : ℝ) (w : List ℕ) :
    Phi (cE t β) w = (w.count t : ℝ) - β * (w.length : ℝ) := by
  induction w with
  | nil => simp [Phi]
  | cons a w ih =>
    rw [Phi_cons, ih, List.count_cons, List.length_cons, cE]
    by_cases h : a = t <;> simp [h] <;> ring

lemma abs_cE_le (t : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : List ℕ) :
    |Phi (cE t β) w| ≤ (w.length : ℝ) := by
  have : (w.count t : ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
  rw [Phi_cE, abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (w.count t)]

variable (τ : ℕ → List ℕ)

def gIter (s k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap τ)^[k] [s]

def gW (s i : ℕ) : ℕ := (gIter τ s i).getD (i - 1) 0

lemma gIter_zero (s : ℕ) : gIter τ s 0 = [s] := rfl

lemma gIter_succ (s k : ℕ) : gIter τ s (k + 1) = (gIter τ s k).flatMap τ := by
  simp only [gIter, Function.iterate_succ_apply']

lemma gIter_le (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (s : ℕ) (hs : s ≤ 1) (k : ℕ) :
    ∀ y ∈ gIter τ s k, y ≤ 1 := by
  induction k with
  | zero => simp [gIter_zero, hs]
  | succ k ih =>
    simp only [gIter_succ, List.mem_flatMap]
    rintro y ⟨x, hx, hy⟩
    exact hτle x (ih x hx) y hy

lemma gIter_prefix_succ (s : ℕ) (rest : List ℕ) (h : τ s = s :: rest) (k : ℕ) :
    gIter τ s k <+: gIter τ s (k + 1) := by
  induction k with
  | zero => simp [gIter_succ, gIter_zero, h]
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    simp only [gIter_succ] at ht ⊢
    exact ⟨t.flatMap τ, by simp [← ht]⟩

lemma gIter_prefix_le (s : ℕ) (rest : List ℕ) (h : τ s = s :: rest) {k K : ℕ} (hk : k ≤ K) :
    gIter τ s k <+: gIter τ s K := by
  induction K, hk using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K hk ih => exact ih.trans (gIter_prefix_succ τ s rest h K)

lemma gIter_len (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length)
    (s : ℕ) (hs : s ≤ 1) (rest : List ℕ) (h : τ s = s :: rest) (h2 : 2 ≤ (τ s).length)
    (k : ℕ) : k + 1 ≤ (gIter τ s k).length := by
  induction k with
  | zero => simp [gIter_zero]
  | succ k ih =>
    obtain ⟨u, hu⟩ := gIter_prefix_le τ s rest h k.zero_le
    have hal := gIter_le τ hτle s hs k
    rw [gIter_succ, ← hu, gIter_zero, List.singleton_append, List.flatMap_cons, List.length_append,
      List.length_flatMap]
    rw [← hu, gIter_zero, List.singleton_append, List.length_cons] at ih
    have := List.length_le_sum_of_one_le (u.map fun x => (τ x).length)
      (by simpa using fun x hx => hpos x (hal x (by rw [← hu]; simp [hx])))
    simp only [List.length_map] at this
    omega

lemma getD_prefix {u v : List ℕ} (h : u <+: v) (n : ℕ) (hn : n < u.length) :
    v.getD n 0 = u.getD n 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

lemma gW_agree (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length)
    (s : ℕ) (hs : s ≤ 1) (rest : List ℕ) (h : τ s = s :: rest) (h2 : 2 ≤ (τ s).length)
    (i K : ℕ) (hiK : i ≤ (gIter τ s K).length) :
    gW τ s i = (gIter τ s K).getD (i - 1) 0 := by
  have hl := gIter_len τ hτle hpos s hs rest h h2
  rcases le_total i K with hik | hki
  · exact (getD_prefix (gIter_prefix_le τ s rest h hik) _ (by have := hl i; omega)).symm
  · exact getD_prefix (gIter_prefix_le τ s rest h hki) _ (by have := hl K; omega)

lemma count_eq (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length)
    (s : ℕ) (hs : s ≤ 1) (rest : List ℕ) (h : τ s = s :: rest) (h2 : 2 ≤ (τ s).length)
    (t K : ℕ) :
    ∀ m, m ≤ (gIter τ s K).length →
      Nat.count (fun i => 1 ≤ i ∧ gW τ s i = t) (m + 1) = ((gIter τ s K).take m).count t := by
  intro m
  induction m with
  | zero => intro _; simp [Nat.count_succ]
  | succ m ih =>
    intro hm
    rw [Nat.count_succ, ih (by omega)]
    have hag := gW_agree τ hτle hpos s hs rest h h2 (m + 1) K hm
    have hlt : m < (gIter τ s K).length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hlt, List.count_append]
    simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some] at hag
    by_cases hx : (gIter τ s K)[m] = t <;> simp [hag, hx]

lemma take_flatMap :
    ∀ (w : List ℕ) (m : ℕ), m ≤ (w.flatMap τ).length →
      ∃ j x r, j ≤ w.length ∧ r ≤ (τ x).length ∧ (x ∈ w ∨ r = 0) ∧
        (w.flatMap τ).take m = (w.take j).flatMap τ ++ (τ x).take r := by
  intro w
  induction w with
  | nil => intro m hm; simp at hm; exact ⟨0, 0, 0, by simp, by simp, Or.inr rfl, by simp [hm]⟩
  | cons a w ih =>
    intro m hm
    rw [List.flatMap_cons] at hm ⊢
    by_cases hma : m ≤ (τ a).length
    · exact ⟨0, a, m, by simp, hma, Or.inl (by simp), by simp [List.take_append_of_le_length hma]⟩
    · push_neg at hma
      obtain ⟨j, x, r, hj, hr, hx, he⟩ := ih (m - (τ a).length) (by rw [List.length_append] at hm; omega)
      refine ⟨j + 1, x, r, by simp; omega, hr, hx.imp_left (by simp +contextual), ?_⟩
      rw [List.take_append, List.take_of_length_le hma.le, he]
      simp

lemma bound_gen (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (s : ℕ) (hs : s ≤ 1)
    (t : ℕ) (β μ M L : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hM1 : 1 ≤ M) (hμM : |μ| ≤ M)
    (hL : ∀ x, ((τ x).length : ℝ) ≤ L)
    (hE : ∀ x, x ≤ 1 → Phi (cE t β) (τ x) = μ * cE t β x) :
    ∀ k m, m ≤ (gIter τ s k).length →
      |((((gIter τ s k).take m).count t : ℕ) : ℝ) - β * m| ≤ (L + 1) * (k + 1) * M ^ k := by
  have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg _) (hL 0)
  intro k
  induction k with
  | zero =>
    intro m hm
    simp only [gIter_zero, List.length_singleton] at hm ⊢
    have h := abs_cE_le t β hβ0 hβ1 ([s].take m)
    rw [Phi_cE, show ([s].take m).length = m by simp; omega] at h
    simp only [CharP.cast_eq_zero, zero_add, mul_one, pow_zero]
    linarith [show (m : ℝ) ≤ 1 by exact_mod_cast hm]
  | succ k ih =>
    intro m hm
    rw [gIter_succ] at hm ⊢
    obtain ⟨j, x, r, hj, hr, hx, he⟩ := take_flatMap τ _ m hm
    have hP := Phi_cE t β (((gIter τ s k).flatMap τ).take m)
    rw [List.length_take_of_le hm] at hP
    rw [← hP, he, Phi_append, Phi_flatMap τ (cE t β) μ hE _
      fun y hy => gIter_le τ hτle s hs k y (List.mem_of_mem_take hy)]
    have h1 : |Phi (cE t β) ((gIter τ s k).take j)| ≤ (L + 1) * (k + 1) * M ^ k := by
      rw [Phi_cE, List.length_take_of_le hj]; exact ih j hj
    have h2 : |Phi (cE t β) ((τ x).take r)| ≤ L :=
      (abs_cE_le t β hβ0 hβ1 _).trans (le_trans (by simp) (hL x))
    have h0 : 0 ≤ (L + 1) * (k + 1) * M ^ k := by positivity
    calc _ ≤ |μ| * ((L + 1) * (k + 1) * M ^ k) + L := by
          exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
      _ ≤ (L + 1) * ((k + 1 : ℕ) + 1) * M ^ (k + 1) := by
        have h5 : 1 ≤ M ^ (k + 1) := one_le_pow₀ hM1
        push_cast
        rw [pow_succ] at h5 ⊢
        nlinarith [mul_le_mul_of_nonneg_right hμM h0, mul_le_mul_of_nonneg_left h5 (by linarith : (0:ℝ) ≤ L + 1)]

end Generic

section Generic2
variable (τ : ℕ → List ℕ)

theorem generic_E (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length)
    (s : ℕ) (hs : s ≤ 1) (rest : List ℕ) (h : τ s = s :: rest) (h2 : 2 ≤ (τ s).length)
    (t : ℕ) (β μ M L lam ψ0 ψ1 : ℝ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM1 : 1 ≤ M) (hμM : |μ| ≤ M) (hMl : M < lam)
    (hψ0 : 0 < ψ0) (hψ1 : 0 < ψ1)
    (hL : ∀ x, ((τ x).length : ℝ) ≤ L)
    (hE : ∀ x, x ≤ 1 → Phi (cE t β) (τ x) = μ * cE t β x)
    (hψ : ∀ x, x ≤ 1 → Phi (fun y => if y = 0 then ψ0 else ψ1) (τ x) =
      lam * (if x = 0 then ψ0 else ψ1)) :
    ∀ ε : ℝ, 0 < ε → ∃ M0 : ℕ, ∀ m : ℕ, M0 ≤ m →
      |((Nat.count (fun i => 1 ≤ i ∧ gW τ s i = t) (m + 1) : ℕ) : ℝ) - β * m| ≤ ε * m := by
  classical
  have hlen := gIter_len τ hτle hpos s hs rest h h2
  set cψ : ℕ → ℝ := fun y => if y = 0 then ψ0 else ψ1 with hcψ
  have hlam0 : 0 < lam := by linarith
  have hPsi : ∀ k, Phi cψ (gIter τ s k) = lam ^ k * cψ s := by
    intro k
    induction k with
    | zero => simp [gIter_zero, Phi]
    | succ k ih =>
      rw [gIter_succ, Phi_flatMap τ cψ lam hψ _ (gIter_le τ hτle s hs k), ih]; ring
  set pm := max ψ0 ψ1
  set pn := min ψ0 ψ1
  have hpn : 0 < pn := lt_min hψ0 hψ1
  have hpm : 0 < pm := hpn.trans_le min_le_max
  have hlenlow : ∀ k, lam ^ k * pn ≤ pm * ((gIter τ s k).length : ℝ) := by
    intro k
    have h1 : Phi cψ (gIter τ s k) ≤ pm * (gIter τ s k).length := by
      simpa [Phi, mul_comm] using List.sum_le_card_nsmul ((gIter τ s k).map cψ) pm
        (by simp only [List.forall_mem_map, hcψ]; intros; split_ifs; exacts [le_max_left _ _, le_max_right _ _])
    have h3 : pn ≤ cψ s := by simp only [hcψ]; split_ifs; exacts [min_le_left _ _, min_le_right _ _]
    rw [hPsi] at h1
    nlinarith [pow_pos hlam0 k]
  have hKex : ∀ m : ℕ, ∃ K, m ≤ (gIter τ s K).length := fun m => ⟨m, by have := hlen m; omega⟩
  let Kf : ℕ → ℕ := fun m => Nat.find (hKex m)
  have hKf : ∀ m, m ≤ (gIter τ s (Kf m)).length := fun m => Nat.find_spec (hKex m)
  have hq0 : 0 < M / lam := by positivity
  have hq1 : M / lam < 1 := by rw [div_lt_one hlam0]; exact hMl
  have hg : Filter.Tendsto (fun K : ℕ => ((K : ℝ) + 1) * M ^ K / lam ^ K) Filter.atTop (nhds 0) := by
    have h3 := (tendsto_self_mul_const_pow_of_lt_one hq0.le hq1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
    rw [add_zero] at h3
    exact h3.congr fun K => by rw [div_pow]; ring
  intro ε hε
  set ε' := ε * pn / ((L + 1) * pm * lam) with hε'
  have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg _) (hL 0)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 (hg.eventually (gt_mem_nhds (by positivity : 0 < ε')))
  refine ⟨(gIter τ s K0).length + 1, fun m hm => ?_⟩
  have hKgt : K0 < Kf m := by
    by_contra hcon
    have := (gIter_prefix_le τ s rest h (not_lt.1 hcon)).length_le
    have := hKf m
    omega
  obtain ⟨K', hK'⟩ : ∃ K', Kf m = K' + 1 := ⟨Kf m - 1, by omega⟩
  have hmK := Nat.find_min (hKex m) (show K' < Kf m by omega)
  push_neg at hmK
  have hA : lam ^ K' * pn ≤ pm * (m : ℝ) := by
    have h2 : ((gIter τ s K').length : ℝ) ≤ m := by exact_mod_cast hmK.le
    nlinarith [hlenlow K']
  have hgK := hK0 (K' + 1) (by omega)
  rw [div_lt_iff₀ (by positivity)] at hgK
  have h3 := count_eq τ hτle hpos s hs rest h h2 t (Kf m) m (hKf m) ▸
    bound_gen τ hτle s hs t β μ M L hβ0.le hβ1 hM1 hμM hL hE (Kf m) m (hKf m)
  rw [hK'] at h3
  push_cast at h3 hgK
  calc _ ≤ (L + 1) * (((K' : ℝ) + 1 + 1) * M ^ (K' + 1)) := by linarith
    _ ≤ (L + 1) * (ε' * lam ^ (K' + 1)) := by gcongr
    _ = ε * pn * lam ^ K' / pm := by rw [hε', pow_succ]; field_simp
    _ ≤ ε * m := by rw [div_le_iff₀ hpm]; nlinarith

end Generic2

theorem generic_tendsto (τ : ℕ → List ℕ) (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1)
    (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length)
    (s : ℕ) (hs : s ≤ 1) (rest : List ℕ) (h : τ s = s :: rest) (h2 : 2 ≤ (τ s).length)
    (t : ℕ) (β μ M L lam ψ0 ψ1 : ℝ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM1 : 1 ≤ M) (hμM : |μ| ≤ M) (hMl : M < lam)
    (hψ0 : 0 < ψ0) (hψ1 : 0 < ψ1)
    (hL : ∀ x, ((τ x).length : ℝ) ≤ L)
    (hE : ∀ x, x ≤ 1 → Phi (cE t β) (τ x) = μ * cE t β x)
    (hψ : ∀ x, x ≤ 1 → Phi (fun y => if y = 0 then ψ0 else ψ1) (τ x) =
      lam * (if x = 0 then ψ0 else ψ1)) :
    Filter.Tendsto
      (fun n : ℕ => ((Nat.nth (fun i => 1 ≤ i ∧ gW τ s i = t) (n - 1) : ℕ) : ℝ) / n)
      Filter.atTop (nhds (1 / β)) := by
  classical
  have hE' := generic_E τ hτle hpos s hs rest h h2 t β μ M L lam ψ0 ψ1 hβ0 hβ1 hM1 hμM hMl hψ0 hψ1 hL hE hψ
  set P : ℕ → Prop := fun i => 1 ≤ i ∧ gW τ s i = t with hP
  have hinf : (setOf P).Infinite := by
    intro hfin
    obtain ⟨M0, hM0⟩ := hE' (β / 2) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt (max (M0 : ℝ) (2 * ((hfin.toFinset.card : ℝ) + 1) / β))
    have h1 := abs_le.1 (hM0 m (by exact_mod_cast (le_max_left _ _).trans hm.le))
    have h3 : ((Nat.count P (m + 1) : ℕ) : ℝ) ≤ hfin.toFinset.card := by
      exact_mod_cast Nat.count_le_card hfin _
    have hm2 := (le_max_right _ _).trans_lt hm
    rw [div_lt_iff₀ hβ0] at hm2
    nlinarith [h1.1]
  have hmem := Nat.nth_mem_of_infinite hinf
  have hN : ∀ n : ℕ, 1 ≤ n → Nat.count P (Nat.nth P (n - 1) + 1) = n := by
    intro n hn
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (hmem (n - 1))]
    omega
  have htop : Filter.Tendsto (fun n : ℕ => Nat.nth P (n - 1)) Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono hinf).tendsto_atTop.comp (Filter.tendsto_sub_atTop_nat 1)
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.nth P (n - 1) : ℝ)) Filter.atTop (nhds β) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M0, hM0⟩ := hE' (ε / 2) (by positivity)
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (htop.eventually_ge_atTop M0)
    refine ⟨max N1 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hb := hM0 _ (hN1 n ((le_max_left _ _).trans hn))
    rw [hN n hn1] at hb
    have hapos : (0 : ℝ) < (Nat.nth P (n - 1) : ℝ) := by exact_mod_cast (hmem (n - 1)).1
    have hdiv : (n : ℝ) / (Nat.nth P (n - 1) : ℝ) - β =
        ((n : ℝ) - β * (Nat.nth P (n - 1) : ℝ)) / (Nat.nth P (n - 1) : ℝ) := by field_simp
    rw [Real.dist_eq, hdiv, abs_div, abs_of_pos hapos, div_lt_iff₀ hapos]
    nlinarith [hb]
  simpa [one_div, inv_div] using h1.inv₀ hβ0.ne'


def tau (x : ℕ) : List ℕ := (sigma x).flatMap sigma

lemma iter_eq (k : ℕ) : iter k = gIter tau 1 k := by
  unfold iter gIter
  have : (fun w : List ℕ => (w.flatMap sigma).flatMap sigma) = fun w : List ℕ => w.flatMap tau := by
    funext w; rw [List.flatMap_assoc]; rfl
  rw [this]

lemma inst_tendsto : Filter.Tendsto (fun n : ℕ => ((a n : ℕ) : ℝ) / n) Filter.atTop (nhds ((1 + Real.sqrt 17) / 4)) := by
  have hr2 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hrl : (4123/1000:ℝ) < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg (17:ℝ)]
  have hrh : Real.sqrt 17 < (4124/1000:ℝ) := by nlinarith [Real.sqrt_nonneg (17:ℝ)]
  have hτle : ∀ x, x ≤ 1 → ∀ y ∈ tau x, y ≤ 1 := by
    intro x hx y hy
    interval_cases x <;> simp [tau, sigma] at hy <;> omega
  have hpos : ∀ x, x ≤ 1 → 1 ≤ (tau x).length := by
    intro x hx; interval_cases x <;> simp [tau, sigma]
  have hs : tau 1 = 1 :: [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] := by simp [tau, sigma]
  have h2 : 2 ≤ (tau 1).length := by simp [tau, sigma]
  have hL : ∀ x, ((tau x).length : ℝ) ≤ 14 := by
    intro x; cases x with
    | zero => simp [tau, sigma] <;> norm_num
    | succ k => simp [tau, sigma] <;> norm_num
  have hE : ∀ x, x ≤ 1 → Phi (cE 1 ((-1/4:ℝ) + (1/4:ℝ) * Real.sqrt 17)) (tau x) = ((13/2:ℝ) + (-3/2:ℝ) * Real.sqrt 17) * cE 1 ((-1/4:ℝ) + (1/4:ℝ) * Real.sqrt 17) x := by
    intro x hx; interval_cases x <;> simp [Phi, cE, tau, sigma] <;> nlinarith [hr2]
  have hψ : ∀ x, x ≤ 1 → Phi (fun y => if y = 0 then (1:ℝ) else ((3/4:ℝ) + (1/4:ℝ) * Real.sqrt 17)) (tau x) =
      ((13/2:ℝ) + (3/2:ℝ) * Real.sqrt 17) * (if x = 0 then (1:ℝ) else ((3/4:ℝ) + (1/4:ℝ) * Real.sqrt 17)) := by
    intro x hx; interval_cases x <;> simp [Phi, tau, sigma] <;> nlinarith [hr2]
  have key := generic_tendsto tau hτle hpos 1 (by norm_num) [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] hs h2 1 ((-1/4:ℝ) + (1/4:ℝ) * Real.sqrt 17) ((13/2:ℝ) + (-3/2:ℝ) * Real.sqrt 17) (1:ℝ) (14:ℝ) ((13/2:ℝ) + (3/2:ℝ) * Real.sqrt 17) 1 ((3/4:ℝ) + (1/4:ℝ) * Real.sqrt 17)
    (by nlinarith [hr2]) (by nlinarith [hr2]) (by norm_num) (by rw [abs_le]; constructor <;> nlinarith [hr2]) (by nlinarith [hr2])
    (by norm_num) (by nlinarith [hr2]) hL hE hψ
  have hfun : (fun i => 1 ≤ i ∧ A285599 i = 1) = (fun i => 1 ≤ i ∧ gW tau 1 i = 1) := by
    funext i; simp [A285599, gW, iter_eq]
  have hlim : ((1 + Real.sqrt 17) / 4) = 1 / ((-1/4:ℝ) + (1/4:ℝ) * Real.sqrt 17) := by
    have hbpos : (0:ℝ) < ((-1/4:ℝ) + (1/4:ℝ) * Real.sqrt 17) := by nlinarith [hr2]
    rw [eq_div_iff hbpos.ne']
    nlinarith [hr2]
  simp only [a, hfun]
  rw [hlim]
  exact key


end OMA.S_oeis_a285601

theorem OMA.solution : type_of% @OMA.S_oeis_a285601.main :=
  OMA.S_oeis_a285601.inst_tendsto
