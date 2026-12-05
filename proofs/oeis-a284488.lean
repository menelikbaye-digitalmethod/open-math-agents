import OMAStatements.S_oeis_a284488
import Mathlib

namespace OMA.S_oeis_a284488

section Generic

def Phi (c : ℕ → ℝ) (w : List ℕ) : ℝ := (w.map c).sum

lemma Phi_nil (c : ℕ → ℝ) : Phi c [] = 0 := by simp [Phi]
lemma Phi_cons (c : ℕ → ℝ) (a : ℕ) (w : List ℕ) : Phi c (a :: w) = c a + Phi c w := by
  simp [Phi]
lemma Phi_append (c : ℕ → ℝ) (u v : List ℕ) : Phi c (u ++ v) = Phi c u + Phi c v := by
  simp [Phi]

lemma Phi_flatMap (τ : ℕ → List ℕ) (c : ℕ → ℝ) (κ : ℝ) (h : ∀ x, x ≤ 1 → Phi c (τ x) = κ * c x) :
    ∀ w : List ℕ, (∀ x ∈ w, x ≤ 1) → Phi c (w.flatMap τ) = κ * Phi c w := by
  intro w
  induction w with
  | nil => intro _; simp [Phi]
  | cons a w ih =>
    intro hw
    rw [List.flatMap_cons, Phi_append, h a (hw a (by simp)),
      ih (fun x hx => hw x (by simp [hx])), Phi_cons]
    ring

def cE (t : ℕ) (β : ℝ) (x : ℕ) : ℝ := (if x = t then 1 else 0) - β

lemma Phi_cE (t : ℕ) (β : ℝ) (w : List ℕ) :
    Phi (cE t β) w = (w.count t : ℝ) - β * (w.length : ℝ) := by
  induction w with
  | nil => simp [Phi]
  | cons a w ih =>
    rw [Phi_cons, ih, List.count_cons, List.length_cons]
    unfold cE
    by_cases h : a = t
    · simp [h]; ring
    · simp [h]; ring

lemma Phi_le (c : ℕ → ℝ) (cm : ℝ) (hc : ∀ x, c x ≤ cm) (w : List ℕ) :
    Phi c w ≤ cm * (w.length : ℝ) := by
  induction w with
  | nil => simp [Phi]
  | cons a w ih =>
    rw [Phi_cons, List.length_cons]
    have := hc a
    push_cast
    nlinarith

lemma abs_cE_le (t : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : List ℕ) :
    |Phi (cE t β) w| ≤ (w.length : ℝ) := by
  rw [Phi_cE]
  have h1 : (w.count t : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast List.count_le_length
  have h2 : (0 : ℝ) ≤ (w.count t : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ (w.length : ℝ) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

variable (τ : ℕ → List ℕ)

def gIter (s k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap τ)^[k] [s]

def gW (s i : ℕ) : ℕ := (gIter τ s i).getD (i - 1) 0

lemma gIter_zero (s : ℕ) : gIter τ s 0 = [s] := rfl

lemma gIter_succ (s k : ℕ) : gIter τ s (k + 1) = (gIter τ s k).flatMap τ := by
  simp only [gIter, Function.iterate_succ_apply']

lemma gIter_le (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (s : ℕ) (hs : s ≤ 1) :
    ∀ k, ∀ y ∈ gIter τ s k, y ≤ 1 := by
  intro k
  induction k with
  | zero => intro y hy; simp [gIter_zero] at hy; omega
  | succ k ih =>
    intro y hy
    rw [gIter_succ, List.mem_flatMap] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact hτle x (ih x hx) y hy

lemma prefix_flatMap {u v : List ℕ} (h : u <+: v) : u.flatMap τ <+: v.flatMap τ := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.flatMap τ, by simp [List.flatMap_append]⟩

lemma gIter_prefix_succ (s : ℕ) (rest : List ℕ) (h : τ s = s :: rest) :
    ∀ k, gIter τ s k <+: gIter τ s (k + 1) := by
  intro k
  induction k with
  | zero =>
    rw [gIter_succ, gIter_zero]
    simp [h]
  | succ k ih =>
    have e1 : gIter τ s (k + 1 + 1) = (gIter τ s (k + 1)).flatMap τ := gIter_succ τ s (k + 1)
    have e2 : gIter τ s (k + 1) = (gIter τ s k).flatMap τ := gIter_succ τ s k
    have := prefix_flatMap τ ih
    rw [← e2] at this
    rw [e1]
    exact this

lemma gIter_prefix_le (s : ℕ) (rest : List ℕ) (h : τ s = s :: rest) {k K : ℕ} (hk : k ≤ K) :
    gIter τ s k <+: gIter τ s K := by
  induction K, hk using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K hk ih => exact ih.trans (gIter_prefix_succ τ s rest h K)

lemma gIter_head (s : ℕ) (rest : List ℕ) (h : τ s = s :: rest) (k : ℕ) :
    ∃ u, gIter τ s k = s :: u := by
  have := gIter_prefix_le τ s rest h (Nat.zero_le k)
  rw [gIter_zero] at this
  obtain ⟨u, hu⟩ := this
  exact ⟨u, hu.symm⟩

lemma len_flatMap_ge (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length) :
    ∀ w : List ℕ, (∀ x ∈ w, x ≤ 1) → w.length ≤ (w.flatMap τ).length := by
  intro w
  induction w with
  | nil => intro _; simp
  | cons a w ih =>
    intro hw
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := hpos a (hw a (by simp))
    have := ih (fun x hx => hw x (by simp [hx]))
    omega

lemma gIter_len (hτle : ∀ x, x ≤ 1 → ∀ y ∈ τ x, y ≤ 1) (hpos : ∀ x, x ≤ 1 → 1 ≤ (τ x).length)
    (s : ℕ) (hs : s ≤ 1) (rest : List ℕ) (h : τ s = s :: rest) (h2 : 2 ≤ (τ s).length) :
    ∀ k, k + 1 ≤ (gIter τ s k).length := by
  intro k
  induction k with
  | zero => simp [gIter_zero]
  | succ k ih =>
    obtain ⟨u, hu⟩ := gIter_head τ s rest h k
    have hal := gIter_le τ hτle s hs k
    rw [gIter_succ, hu, List.flatMap_cons, List.length_append]
    have hu' : ∀ x ∈ u, x ≤ 1 := fun x hx => hal x (by rw [hu]; simp [hx])
    have := len_flatMap_ge τ hpos u hu'
    rw [hu, List.length_cons] at ih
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
  unfold gW
  rcases le_total i K with hik | hki
  · have hp := gIter_prefix_le τ s rest h hik
    have := hl i
    exact (getD_prefix hp (i - 1) (by omega)).symm
  · have hp := gIter_prefix_le τ s rest h hki
    have := hl K
    exact getD_prefix hp (i - 1) (by omega)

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
    simp only [Nat.add_sub_cancel] at hag
    have hlt : m < (gIter τ s K).length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hlt, List.count_append]
    simp only [Option.toList_some]
    have hget : (gIter τ s K).getD m 0 = (gIter τ s K)[m] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hget] at hag
    by_cases hx : (gIter τ s K)[m] = t
    · simp [hag, hx]
    · simp [hag, hx]

lemma take_flatMap :
    ∀ (w : List ℕ) (m : ℕ), m ≤ (w.flatMap τ).length →
      ∃ j x r, j ≤ w.length ∧ r ≤ (τ x).length ∧ (x ∈ w ∨ r = 0) ∧
        (w.flatMap τ).take m = (w.take j).flatMap τ ++ (τ x).take r := by
  intro w
  induction w with
  | nil =>
    intro m hm
    simp at hm
    exact ⟨0, 0, 0, by simp, by simp, Or.inr rfl, by simp [hm]⟩
  | cons a w ih =>
    intro m hm
    rw [List.flatMap_cons] at hm ⊢
    by_cases hma : m ≤ (τ a).length
    · refine ⟨0, a, m, by simp, hma, Or.inl (by simp), ?_⟩
      rw [List.take_append_of_le_length hma]
      simp
    · push_neg at hma
      have hm' : m - (τ a).length ≤ (w.flatMap τ).length := by
        rw [List.length_append] at hm; omega
      obtain ⟨j, x, r, hj, hr, hx, he⟩ := ih _ hm'
      refine ⟨j + 1, x, r, by simp; omega, hr, ?_, ?_⟩
      · rcases hx with hx | hx
        · exact Or.inl (by simp [hx])
        · exact Or.inr hx
      · rw [List.take_append, List.take_of_length_le (le_of_lt hma), he]
        simp [List.flatMap_cons, List.append_assoc]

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
    simp only [gIter_zero, List.length_singleton] at hm
    have h := abs_cE_le t β hβ0 hβ1 (([s]).take m)
    rw [Phi_cE] at h
    have hlen : (([s]).take m).length ≤ 1 := by simp [List.length_take] <;> omega
    have hlen' : ((([s]).take m).length : ℝ) ≤ 1 := by exact_mod_cast hlen
    have hlm : (([s]).take m).length = m := by simp [List.length_take] <;> omega
    rw [gIter_zero]
    rw [hlm] at h
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add]
    rw [hlm] at hlen'
    nlinarith
  | succ k ih =>
    intro m hm
    rw [gIter_succ] at hm ⊢
    obtain ⟨j, x, r, hj, hr, hx, he⟩ := take_flatMap τ _ m hm
    have hal := gIter_le τ hτle s hs k
    have hlenm : ((((gIter τ s k).flatMap τ).take m).length) = m := by
      rw [List.length_take]; exact min_eq_left hm
    have hP := Phi_cE t β (((gIter τ s k).flatMap τ).take m)
    rw [hlenm] at hP
    rw [← hP, he, Phi_append]
    have hal' : ∀ y ∈ (gIter τ s k).take j, y ≤ 1 := fun y hy =>
      hal y (List.mem_of_mem_take hy)
    rw [Phi_flatMap τ (cE t β) μ hE _ hal']
    have h1 := ih j hj
    have hjl : (((gIter τ s k).take j).length : ℝ) = j := by
      have : ((gIter τ s k).take j).length = j := by rw [List.length_take]; exact min_eq_left hj
      exact_mod_cast this
    have h2 : |Phi (cE t β) ((τ x).take r)| ≤ L := by
      refine le_trans (abs_cE_le t β hβ0 hβ1 _) ?_
      refine le_trans ?_ (hL x)
      have : ((τ x).take r).length ≤ r := by simp [List.length_take]
      have : ((τ x).take r).length ≤ (τ x).length := by rw [List.length_take]; exact min_le_right _ _
      exact_mod_cast this
    have h1' : |Phi (cE t β) ((gIter τ s k).take j)| ≤ (L + 1) * (k + 1) * M ^ k := by
      rw [Phi_cE, hjl]; exact h1
    calc |μ * Phi (cE t β) ((gIter τ s k).take j) + Phi (cE t β) ((τ x).take r)|
        ≤ |μ * Phi (cE t β) ((gIter τ s k).take j)| + |Phi (cE t β) ((τ x).take r)| := abs_add_le _ _
      _ ≤ |μ| * ((L + 1) * (k + 1) * M ^ k) + L := by
        rw [abs_mul]
        gcongr
      _ ≤ M * ((L + 1) * (k + 1) * M ^ k) + L := by
        have : 0 ≤ (L + 1) * (k + 1) * M ^ k := by positivity
        nlinarith
      _ ≤ (L + 1) * ((k + 1 : ℕ) + 1) * M ^ (k + 1) := by
        have hMk : 1 ≤ M ^ k := one_le_pow₀ hM1
        push_cast
        have : L ≤ (L + 1) * M ^ (k + 1) := by
          have : 1 ≤ M ^ (k + 1) := one_le_pow₀ hM1
          nlinarith
        rw [pow_succ]
        nlinarith [mul_nonneg (add_nonneg hL0 zero_le_one) (pow_nonneg (le_trans zero_le_one hM1) k)]

end Generic

section Generic2
variable (τ : ℕ → List ℕ)

lemma len_mono (s : ℕ) (rest : List ℕ) (h : τ s = s :: rest) {k K : ℕ} (hk : k ≤ K) :
    (gIter τ s k).length ≤ (gIter τ s K).length :=
  (gIter_prefix_le τ s rest h hk).length_le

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
  have hlam : 1 < lam := lt_of_le_of_lt hM1 hMl
  have hlam0 : 0 < lam := by linarith
  have hPsi : ∀ k, Phi cψ (gIter τ s k) = lam ^ k * cψ s := by
    intro k
    induction k with
    | zero => simp [gIter_zero, Phi]
    | succ k ih =>
      rw [gIter_succ, Phi_flatMap τ cψ lam hψ _ (gIter_le τ hτle s hs k), ih]; ring
  set pm := max ψ0 ψ1 with hpm_def
  set pn := min ψ0 ψ1 with hpn_def
  have hpn : 0 < pn := lt_min hψ0 hψ1
  have hpnm : pn ≤ pm := min_le_max
  have hpm : 0 < pm := lt_of_lt_of_le hpn hpnm
  have hcle : ∀ y, cψ y ≤ pm := by
    intro y; simp only [hcψ]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hcge : pn ≤ cψ s := by
    simp only [hcψ]; split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hlenlow : ∀ k, lam ^ k * pn ≤ pm * ((gIter τ s k).length : ℝ) := by
    intro k
    have h1 := Phi_le cψ pm hcle (gIter τ s k)
    rw [hPsi] at h1
    have h3 : lam ^ k * pn ≤ lam ^ k * cψ s := mul_le_mul_of_nonneg_left hcge (by positivity)
    linarith
  have hKex : ∀ m : ℕ, ∃ K, m ≤ (gIter τ s K).length := fun m => ⟨m, by have := hlen m; omega⟩
  let Kf : ℕ → ℕ := fun m => Nat.find (hKex m)
  have hKf : ∀ m, m ≤ (gIter τ s (Kf m)).length := fun m => Nat.find_spec (hKex m)
  have hKmin : ∀ m K, K < Kf m → ¬ m ≤ (gIter τ s K).length := fun m K hK => Nat.find_min (hKex m) hK
  have hbd : ∀ m : ℕ, |((Nat.count (fun i => 1 ≤ i ∧ gW τ s i = t) (m + 1) : ℕ) : ℝ) - β * m|
      ≤ (L + 1) * ((Kf m : ℝ) + 1) * M ^ (Kf m) := by
    intro m
    rw [count_eq τ hτle hpos s hs rest h h2 t (Kf m) m (hKf m)]
    exact bound_gen τ hτle s hs t β μ M L hβ0.le hβ1 hM1 hμM hL hE (Kf m) m (hKf m)
  have hq0 : 0 < M / lam := by positivity
  have hq1 : M / lam < 1 := by rw [div_lt_one hlam0]; exact hMl
  have hg : Filter.Tendsto (fun K : ℕ => ((K : ℝ) + 1) * M ^ K / lam ^ K) Filter.atTop (nhds 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one hq0.le hq1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr (fun K => ?_)
    rw [div_pow]; ring
  have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg _) (hL 0)
  intro ε hε
  set ε' := ε * pn / ((L + 1) * pm * lam) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 (hg.eventually (gt_mem_nhds hε'pos))
  refine ⟨(gIter τ s K0).length + 1, fun m hm => ?_⟩
  have hKgt : K0 < Kf m := by
    by_contra hcon
    push_neg at hcon
    have := len_mono τ s rest h hcon
    have := hKf m
    omega
  obtain ⟨K', hK'⟩ : ∃ K', Kf m = K' + 1 := ⟨Kf m - 1, by omega⟩
  have hK'lt : K' < Kf m := by omega
  have hmK := hKmin m K' hK'lt
  push_neg at hmK
  have hA : lam ^ K' * pn ≤ pm * (m : ℝ) := by
    have h1 := hlenlow K'
    have h2 : ((gIter τ s K').length : ℝ) ≤ m := by exact_mod_cast hmK.le
    nlinarith
  have hgK := hK0 (K' + 1) (by omega)
  rw [div_lt_iff₀ (by positivity)] at hgK
  have h3 := hbd m
  rw [hK'] at h3
  push_cast at h3 hgK
  have hlp : lam ^ (K' + 1) = lam ^ K' * lam := pow_succ _ _
  calc _ ≤ (L + 1) * ((K' : ℝ) + 1 + 1) * M ^ (K' + 1) := h3
    _ = (L + 1) * (((K' : ℝ) + 1 + 1) * M ^ (K' + 1)) := by ring
    _ ≤ (L + 1) * (ε' * lam ^ (K' + 1)) := by gcongr
    _ = ε * pn * lam ^ K' / pm := by
      rw [hε', hlp]; field_simp
    _ ≤ ε * m := by
      rw [div_le_iff₀ hpm]; nlinarith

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
    have hc := fun n => Nat.count_le_card hfin n
    set B := hfin.toFinset.card with hB
    obtain ⟨m, hm⟩ := exists_nat_gt (max (M0 : ℝ) (2 * ((B : ℝ) + 1) / β))
    have hm1 : M0 ≤ m := by
      have := lt_of_le_of_lt (le_max_left _ _) hm
      exact_mod_cast this.le
    have hm2 : 2 * ((B : ℝ) + 1) / β < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ hβ0] at hm2
    have h1 := hM0 m hm1
    have h2 := hc (m + 1)
    have h3 : ((Nat.count P (m + 1) : ℕ) : ℝ) ≤ B := by exact_mod_cast h2
    rw [abs_le] at h1
    nlinarith [h1.1]
  have hmem := Nat.nth_mem_of_infinite hinf
  have hcnt := Nat.count_nth_of_infinite hinf
  have hN : ∀ n : ℕ, 1 ≤ n → Nat.count P (Nat.nth P (n - 1) + 1) = n := by
    intro n hn
    rw [Nat.count_succ, hcnt, if_pos (hmem (n - 1))]
    omega
  have htop : Filter.Tendsto (fun n : ℕ => Nat.nth P (n - 1)) Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono hinf).tendsto_atTop.comp (Filter.tendsto_sub_atTop_nat 1)
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.nth P (n - 1) : ℝ)) Filter.atTop (nhds β) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M0, hM0⟩ := hE' (ε / 2) (by positivity)
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (htop.eventually_ge_atTop M0)
    refine ⟨max N1 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn2 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have ha := hN1 n hn2
    have hge1 : 1 ≤ Nat.nth P (n - 1) := (hmem (n - 1)).1
    have hb := hM0 _ ha
    rw [hN n hn1] at hb
    have hapos : (0 : ℝ) < (Nat.nth P (n - 1) : ℝ) := by exact_mod_cast hge1
    have hdiv : (n : ℝ) / (Nat.nth P (n - 1) : ℝ) - β =
        ((n : ℝ) - β * (Nat.nth P (n - 1) : ℝ)) / (Nat.nth P (n - 1) : ℝ) := by
      field_simp
    rw [Real.dist_eq, hdiv, abs_div, abs_of_pos hapos, div_lt_iff₀ hapos]
    nlinarith [hb]
  have h2 := h1.inv₀ hβ0.ne'
  rw [one_div]
  refine h2.congr (fun n => ?_)
  rw [inv_div]


def toN (b : Bool) : ℕ := if b then 1 else 0

def tau (x : ℕ) : List ℕ := (twice (decide (x = 1))).map toN

lemma toN_inj : Function.Injective toN := by
  intro a b h; cases a <;> cases b <;> simp [toN] at h ⊢

lemma tau_eq (b : Bool) : tau (toN b) = (twice b).map toN := by
  cases b <;> simp [tau, toN]

lemma it_lin (k : ℕ) (w : List ℕ) : (fun w : List ℕ => w.flatMap tau)^[k] w =
    w.flatMap (fun x => (fun w : List ℕ => w.flatMap tau)^[k] [x]) := by
  induction k with
  | zero => simp [List.flatMap_singleton']
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, List.flatMap_assoc]
    congr 1
    funext x
    rw [Function.iterate_succ_apply']

lemma block_map : ∀ (k : ℕ) (b : Bool), (block k b).map toN = gIter tau (toN b) k := by
  intro k
  induction k with
  | zero => intro b; simp [block, gIter_zero]
  | succ k ih =>
    intro b
    have e1 : gIter tau (toN b) (k + 1) = (fun w : List ℕ => w.flatMap tau)^[k] ((twice b).map toN) := by
      unfold gIter
      rw [Function.iterate_succ_apply]
      congr 1
      simp [tau_eq]
    rw [e1, it_lin, block, List.map_flatMap, List.flatMap_map]
    congr 1
    funext c
    rw [ih c]
    rfl

lemma hτle : ∀ x, x ≤ 1 → ∀ y ∈ tau x, y ≤ 1 := by
  intro x hx y hy
  interval_cases x <;> simp [tau, twice, image, toN] at hy <;> omega

lemma hpos : ∀ x, x ≤ 1 → 1 ≤ (tau x).length := by
  intro x hx; interval_cases x <;> simp [tau, twice, image]

lemma hs : tau 0 = 0 :: (tau 0).tail := by
  simp [tau, twice, image, toN]

lemma h2 : 2 ≤ (tau 0).length := by simp [tau, twice, image]

lemma hcont : ∀ x, x ≤ 1 → 0 ∈ tau x := by
  intro x hx; interval_cases x <;> simp [tau, twice, image, toN]

lemma cnt_ge_aux : ∀ w : List ℕ, (∀ x ∈ w, x ≤ 1) → w.length ≤ ((w.flatMap tau).count 0) := by
  intro w
  induction w with
  | nil => intro _; simp
  | cons a w ih =>
    intro hw
    rw [List.flatMap_cons, List.count_append, List.length_cons]
    have h1 : 1 ≤ (tau a).count 0 := List.count_pos_iff.2 (hcont a (hw a (by simp)))
    have := ih (fun x hx => hw x (by simp [hx]))
    omega

lemma cnt_ge (n : ℕ) (hn : 1 ≤ n) : n ≤ (gIter tau 0 n).count 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [gIter_succ]
  have hl := gIter_len tau hτle hpos 0 (by norm_num) _ hs h2 k
  have := cnt_ge_aux (gIter tau 0 k) (gIter_le tau hτle 0 (by norm_num) k)
  omega

lemma eo_spec : ∀ (w : List Bool) (n : ℕ), 1 ≤ n → n ≤ w.count false →
    1 ≤ endOfZero n w ∧ endOfZero n w ≤ w.length ∧ w.getD (endOfZero n w - 1) false = false ∧
      (w.take (endOfZero n w - 1)).count false = n - 1 := by
  intro w
  induction w with
  | nil => intro n hn hc; simp at hc; omega
  | cons c xs ih =>
    intro n hn hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    by_cases hcb : c = false
    · subst hcb
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [endOfZero]
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have e : endOfZero (m' + 1 + 1) (false :: xs) = endOfZero (m' + 1) xs + 1 := by simp [endOfZero]
        have hc' : m' + 1 ≤ xs.count false := by simp [List.count_cons] at hc; omega
        obtain ⟨h1, h2, h3, h4⟩ := ih (m' + 1) (by omega) hc'
        rw [e]
        obtain ⟨q, hq⟩ : ∃ q, endOfZero (m' + 1) xs = q + 1 := ⟨endOfZero (m' + 1) xs - 1, by omega⟩
        rw [hq] at h2 h3 h4 ⊢
        refine ⟨by omega, by simp; omega, ?_, ?_⟩
        · simpa using h3
        · simp only [Nat.add_sub_cancel] at h4 ⊢
          rw [List.take_succ_cons, List.count_cons]
          simp [h4]
    · have e : endOfZero (m + 1) (c :: xs) = endOfZero (m + 1) xs + 1 := by
        cases c <;> simp_all [endOfZero]
      have hc' : m + 1 ≤ xs.count false := by
        have : (c :: xs).count false = xs.count false := by
          rw [List.count_cons]; simp [hcb]
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (m + 1) (by omega) hc'
      rw [e]
      obtain ⟨q, hq⟩ : ∃ q, endOfZero (m + 1) xs = q + 1 := ⟨endOfZero (m + 1) xs - 1, by omega⟩
      rw [hq] at h2 h3 h4 ⊢
      refine ⟨by omega, by simp; omega, ?_, ?_⟩
      · simpa using h3
      · simp only [Nat.add_sub_cancel] at h4 ⊢
        rw [List.take_succ_cons, List.count_cons]
        simp [hcb, h4]

lemma a_eq (n : ℕ) (hn : 1 ≤ n) :
    a n = Nat.nth (fun i => 1 ≤ i ∧ gW tau 0 i = 0) (n - 1) := by
  have hmap : (block n false).map toN = gIter tau 0 n := by
    simpa [toN] using block_map n false
  have hT : toN false = 0 := by simp [toN]
  have hcnt : n ≤ (block n false).count false := by
    have h := cnt_ge n hn
    rw [← hmap] at h
    have h' := List.count_map_of_injective (block n false) toN toN_inj false
    rw [hT] at h'
    omega
  obtain ⟨h1, h2', h3, h4⟩ := eo_spec (block n false) n hn hcnt
  have hlen : (block n false).length = (gIter tau 0 n).length := by rw [← hmap]; simp
  have hp : a n = endOfZero n (block n false) := rfl
  rw [hp]
  set p := endOfZero n (block n false) with hpdef
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hlq : q ≤ (gIter tau 0 n).length := by omega
  have hq1 : q + 1 ≤ (gIter tau 0 n).length := by omega
  have hgw : gW tau 0 p = 0 := by
    rw [hq, gW_agree tau hτle hpos 0 (by norm_num) _ hs h2 (q + 1) n hq1]
    simp only [Nat.add_sub_cancel]
    rw [← hmap]
    have h3' : (block n false).getD q false = false := by
      rw [hq] at h3; simpa using h3
    have this : ((block n false).map toN).getD q 0 = toN ((block n false).getD q false) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases ((block n false)[q]?) <;> simp [toN]
    rw [this, h3', hT]
  have hPp : (1 ≤ p ∧ gW tau 0 p = 0) := ⟨h1, hgw⟩
  have hcn : Nat.count (fun i => 1 ≤ i ∧ gW tau 0 i = 0) p = n - 1 := by
    rw [hq, count_eq tau hτle hpos 0 (by norm_num) _ hs h2 0 n q hlq, ← hmap, ← List.map_take]
    have h' := List.count_map_of_injective ((block n false).take q) toN toN_inj false
    rw [hT] at h'
    rw [h']
    rw [hq] at h4
    simpa using h4
  have := Nat.nth_count (p := fun i => 1 ≤ i ∧ gW tau 0 i = 0) hPp
  rw [hcn] at this
  exact this.symm

lemma key_t : Filter.Tendsto
    (fun n : ℕ => ((Nat.nth (fun i => 1 ≤ i ∧ gW tau 0 i = 0) (n - 1) : ℕ) : ℝ) / n)
    Filter.atTop (nhds (1 / ((1:ℝ) + (-1/3:ℝ) * Real.sqrt 3))) := by
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrl : (1732050/1000000:ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have hrh : Real.sqrt 3 < (1732051/1000000:ℝ) := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have hL : ∀ x, ((tau x).length : ℝ) ≤ 10 := by
    intro x
    by_cases hx : x = 1
    · subst hx; simp [tau, twice, image]
    · simp [tau, twice, image, hx]
      all_goals norm_num
  have hE : ∀ x, x ≤ 1 → Phi (cE 0 ((1:ℝ) + (-1/3:ℝ) * Real.sqrt 3)) (tau x) = ((4:ℝ) + (-2:ℝ) * Real.sqrt 3) * cE 0 ((1:ℝ) + (-1/3:ℝ) * Real.sqrt 3) x := by
    intro x hx; interval_cases x <;> simp [Phi, cE, tau, twice, image, toN] <;> nlinarith [hr2]
  have hψ : ∀ x, x ≤ 1 → Phi (fun y => if y = 0 then (1:ℝ) else ((1:ℝ) + (1:ℝ) * Real.sqrt 3)) (tau x) =
      ((4:ℝ) + (2:ℝ) * Real.sqrt 3) * (if x = 0 then (1:ℝ) else ((1:ℝ) + (1:ℝ) * Real.sqrt 3)) := by
    intro x hx; interval_cases x <;> simp [Phi, tau, twice, image, toN] <;> nlinarith [hr2]
  exact generic_tendsto tau hτle hpos 0 (by norm_num) _ hs h2 0 ((1:ℝ) + (-1/3:ℝ) * Real.sqrt 3) ((4:ℝ) + (-2:ℝ) * Real.sqrt 3) (1:ℝ) (10:ℝ) ((4:ℝ) + (2:ℝ) * Real.sqrt 3) 1 ((1:ℝ) + (1:ℝ) * Real.sqrt 3)
    (by nlinarith [hr2]) (by nlinarith [hr2]) (by norm_num) (by rw [abs_le]; constructor <;> nlinarith [hr2]) (by nlinarith [hr2])
    (by norm_num) (by nlinarith [hr2]) hL hE hψ

end OMA.S_oeis_a284488

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284488.main) := by
  intro h
  have key := OMA.S_oeis_a284488.key_t
  have h' : Filter.Tendsto
      (fun n : ℕ => ((Nat.nth (fun i => 1 ≤ i ∧ OMA.S_oeis_a284488.gW OMA.S_oeis_a284488.tau 0 i = 0) (n - 1) : ℕ) : ℝ) / n)
      Filter.atTop (nhds ((7 + Real.sqrt 13) / 6)) := by
    refine h.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    rw [OMA.S_oeis_a284488.a_eq n hn]
  have hu := tendsto_nhds_unique h' key
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrl : (1732050/1000000:ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have hrh : Real.sqrt 3 < (1732051/1000000:ℝ) := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h13l : (3605/1000:ℝ) < Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg (13:ℝ)]
  have h13h : Real.sqrt 13 < (3606/1000:ℝ) := by nlinarith [Real.sqrt_nonneg (13:ℝ)]
  have hbpos : (0:ℝ) < ((1:ℝ) + (-1/3:ℝ) * Real.sqrt 3) := by nlinarith [hr2]
  have hcB : ((7 + Real.sqrt 13) / 6) * ((1:ℝ) + (-1/3:ℝ) * Real.sqrt 3) = 1 := by
    rw [hu]; exact one_div_mul_cancel hbpos.ne'
  nlinarith [hr2, h13, mul_nonneg (sub_nonneg.2 h13l.le) (sub_nonneg.2 hrl.le), mul_nonneg (sub_nonneg.2 h13l.le) (sub_nonneg.2 hrh.le),
    mul_nonneg (sub_nonneg.2 h13h.le) (sub_nonneg.2 hrl.le), mul_nonneg (sub_nonneg.2 h13h.le) (sub_nonneg.2 hrh.le)]
