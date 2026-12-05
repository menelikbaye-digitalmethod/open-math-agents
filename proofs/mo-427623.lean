import OMAStatements.S_mo_427623

namespace Proof_S_mo_427623

open Finset

variable {α : Type} [DecidableEq α]

-- Occupancies below count the balls above the permanent bottom ball.
def put (x : α → ℕ) (i : α) : α → ℕ :=
  Function.update x i (x i + 1)

def take (x : α → ℕ) (i : α) : α → ℕ :=
  Function.update x i (x i - 1)

def Step (c : α → ℝ) (x y : α → ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < x i ∧ c j * (y j : ℝ) < c i * (x i : ℝ) ∧
    y = put (take x i) j

inductive Path (c : α → ℝ) : (α → ℕ) → (α → ℕ) → ℕ → Prop
  | nil (x) : Path c x x 0
  | cons {x y z l} : Step c x y → Path c y z l → Path c x z (l + 1)

def Run (c : α → ℝ) (x y : α → ℕ) (l : ℕ) : Prop :=
  ∃ L ≥ l, Path c x y L

theorem Path.trans {c : α → ℝ} {x y z : α → ℕ} {a b : ℕ}
    (h : Path c x y a) (k : Path c y z b) : Path c x z (a + b) := by
  induction h with
  | nil => simpa using k
  | cons h _ ih =>
    simpa [Nat.add_right_comm] using Path.cons h (ih k)

theorem Run.trans {c : α → ℝ} {x y z : α → ℕ} {a b : ℕ}
    (h : Run c x y a) (k : Run c y z b) : Run c x z (a + b) := by
  obtain ⟨a', ha, h⟩ := h
  obtain ⟨b', hb, k⟩ := k
  exact ⟨a' + b', Nat.add_le_add ha hb, h.trans k⟩

theorem Run.weaken {c : α → ℝ} {x y : α → ℕ} {a b : ℕ}
    (h : Run c x y a) (hab : b ≤ a) : Run c x y b := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hab.trans hL, h⟩

theorem Run.refl (c : α → ℝ) (x : α → ℕ) : Run c x x 0 :=
  ⟨0, le_rfl, .nil x⟩

theorem put_take (x : α → ℕ) (i : α) : take (put x i) i = x := by
  ext k
  by_cases h : k = i <;> simp [put, take, h]

theorem step_put {c : α → ℝ} (x : α → ℕ) {i j : α} (hij : i ≠ j)
    (h : c j * ((x j : ℝ) + 1) < c i * ((x i : ℝ) + 1)) :
    Step c (put x i) (put x j) := by
  refine ⟨i, j, hij, by simp [put], ?_, by rw [put_take]⟩
  simpa [put] using h

theorem route {c : α → ℝ} (x : α → ℕ) (p : ℕ → α) (l : ℕ)
    (hp : ∀ t < l, c (p (t+1)) * ((x (p (t+1)) : ℝ) + 1) <
      c (p t) * ((x (p t) : ℝ) + 1)) :
    Path c (put x (p 0)) (put x (p l)) l := by
  induction l with
  | zero => exact .nil _
  | succ l ih =>
    have h := hp l (Nat.lt_succ_self _)
    have hne : p l ≠ p (l+1) := by
      intro he
      rw [← he] at h
      exact (lt_irrefl _ h)
    exact (ih (fun t ht => hp t (by omega))).trans
      (.cons (step_put x hne h) (.nil _))

def shift (x : α → ℕ) (i j : α) (a : ℕ) : α → ℕ :=
  Function.update (Function.update x i (x i - a)) j (x j + a)

theorem shift_zero (x : α → ℕ) (i j : α) : shift x i j 0 = x := by
  ext k
  by_cases h : k = j
  · simp [shift, h]
  · by_cases h' : k = i <;> simp [shift, h, h']

theorem shift_succ (x : α → ℕ) {i j : α} (hij : i ≠ j) (a : ℕ) :
    put (take (shift x i j a) i) j = shift x i j (a+1) := by
  ext k
  by_cases h : k = j
  · subst k
    simp [put, take, shift, hij.symm, Nat.add_assoc]
  · by_cases h' : k = i
    · subst k
      simp [put, take, shift, hij, Nat.sub_sub]
    · simp [put, take, shift, h, h']

theorem repeat_route {c : α → ℝ} (x : α → ℕ) {i j : α}
    (a l : ℕ) (ha : a ≤ x i)
    (h : ∀ b < a, Path c (shift x i j b) (shift x i j (b+1)) l) :
    Path c x (shift x i j a) (a*l) := by
  induction a with
  | zero => simpa [shift_zero] using Path.nil (c := c) x
  | succ a ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega) (fun b hb => h b (by omega))).trans (h a (by omega))

theorem put_take_of_pos (x : α → ℕ) (i : α) (hi : 0 < x i) :
    put (take x i) i = x := by
  ext k
  by_cases h : k = i
  · subst k
    simp [put, take, Nat.sub_add_cancel hi]
  · simp [put, take, h]

variable [Fintype α]

theorem sum_shift (x : α → ℕ) {i j : α} (hij : i ≠ j) {a : ℕ} (ha : a ≤ x i) :
    ∑ k, shift x i j a k = ∑ k, x k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ x (Finset.mem_univ j)]
  have hi : i ∈ (Finset.univ : Finset α).erase j := by simp [hij]
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ x hi]
  have he : ∑ k ∈ ((Finset.univ : Finset α).erase j).erase i, shift x i j a k =
      ∑ k ∈ ((Finset.univ : Finset α).erase j).erase i, x k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp [shift, hk.1, hk.2]
  rw [he]
  simp [shift, hij]
  omega

theorem step_sum {c : α → ℝ} {x y : α → ℕ} (h : Step c x y) :
    ∑ i, y i = ∑ i, x i := by
  obtain ⟨i, j, hij,hi,_,rfl⟩ := h
  have he : put (take x i) j = shift x i j 1 := by
    simpa only [shift_zero] using shift_succ x hij 0
  rw [he, sum_shift x hij hi]

theorem path_sum {c : α → ℝ} {x y : α → ℕ} {l : ℕ} (h : Path c x y l) :
    ∑ i, y i = ∑ i, x i := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact ih.trans (step_sum h)

theorem run_sum {c : α → ℝ} {x y : α → ℕ} {l : ℕ} (h : Run c x y l) :
    ∑ i, y i = ∑ i, x i := by
  obtain ⟨_, _, h⟩ := h
  exact path_sum h

def excess (x y : α → ℕ) : ℕ := ∑ i, (x i - y i)

-- Greedily match a surplus box to a deficit box when all such moves are cheap.
theorem redistribute {c : α → ℝ} (hc : ∀ i, 0 < c i) (x y : α → ℕ)
    (hs : ∑ i, x i = ∑ i, y i)
    (h : ∀ i j, y i < x i → x j < y j → c j * ((∑ k, y k : ℕ) : ℝ) < c i) :
    Run c x y 0 := by
  generalize hm : excess x y = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases he : x = y
    · subst x
      exact Run.refl _ _
    have hl : ¬ ∀ i, x i ≤ y i := by
      intro hle
      have heq := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hle i)
      exact he (funext fun i => heq.mp hs i (Finset.mem_univ _))
    have hr : ¬ ∀ j, y j ≤ x j := by
      intro hle
      have heq := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hle i)
      exact he (funext fun i => (heq.mp hs.symm i (Finset.mem_univ _)).symm)
    push Not at hl hr
    obtain ⟨i, hi⟩ := hl
    obtain ⟨j, hj⟩ := hr
    have hij : i ≠ j := by
      intro e
      subst j
      omega
    let z := put (take x i) j
    have hzi : z i = x i - 1 := by simp [z, put, take, hij]
    have hzj : z j = x j + 1 := by simp [z, put, take, hij.symm]
    have hzk (k) (hki : k ≠ i) (hkj : k ≠ j) : z k = x k := by
      simp [z, put, take, hki, hkj]
    have hstep : Step c x z := by
      refine ⟨i, j, hij, by omega, ?_, rfl⟩
      have ha : z j ≤ ∑ k, y k :=
        (by rw [hzj]; omega : z j ≤ y j).trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      have hb : (1 : ℝ) ≤ x i := by exact_mod_cast (show 1 ≤ x i by omega)
      calc
        c j * (z j : ℝ) ≤ c j * ((∑ k, y k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (hc j).le
        _ < c i := h i j hi hj
        _ ≤ c i * (x i : ℝ) := by simpa using mul_le_mul_of_nonneg_left hb (hc i).le
    have hex : excess z y < m := by
      rw [← hm, excess, excess, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun k => x k - y k) (Finset.mem_univ i)]
      have hle : ∑ k ∈ (Finset.univ : Finset α).erase i, (z k - y k) ≤
          ∑ k ∈ (Finset.univ : Finset α).erase i, (x k - y k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hki := (Finset.mem_erase.mp hk).1
        by_cases hkj : k = j
        · subst k
          rw [hzj]
          omega
        · rw [hzk k hki hkj]
      rw [hzi]
      omega
    have hh : ∀ k l, y k < z k → z l < y l →
        c l * ((∑ k, y k : ℕ) : ℝ) < c k := by
      intro k l hk hl
      apply h
      · by_cases e : k = i
        · subst k
          omega
        · by_cases e' : k = j
          · subst k
            omega
          · rwa [hzk k e e'] at hk
      · by_cases e : l = j
        · subst l
          omega
        · by_cases e' : l = i
          · subst l
            omega
          · rwa [hzk l e' e] at hl
    have tail := ih (excess z y) hex z ((step_sum hstep).trans hs) hh rfl
    have head : Run c x z 1 := ⟨1, le_rfl, .cons hstep (.nil _)⟩
    exact (head.trans tail).weaken (Nat.zero_le _)


-- Pass each of the transferring balls through all the corridor boxes in order.
-- Once it reaches the destination, the corridor is back at its original occupancy.
omit [Fintype α] in
theorem tunnel {c : α → ℝ} (hc : ∀ i, 0 < c i) {r : ℕ} (hr : 0 < r)
    (g : Fin r → α) (hg : StrictAnti (fun k => c (g k))) (x : α → ℕ)
    {i j : α} (hij : i ≠ j) (hgi : ∀ k, g k ≠ i) (hgj : ∀ k, g k ≠ j)
    (a h : ℕ) (ha : a ≤ x i) (hh : ∀ k, x (g k) = h)
    (hin : ∀ k, c (g k) * ((h : ℝ) + 1) < c i * ((x i - a : ℕ) : ℝ))
    (hout : ∀ k, c j * ((x j + a : ℕ) : ℝ) < c (g k) * ((h : ℝ) + 1)) :
    Run c x (shift x i j a) (a*(r+1)) := by
  refine ⟨_, le_rfl, repeat_route x (i := i) (j := j) a (r+1) ha ?_⟩
  intro b hb
  let z := take (shift x i j b) i
  have hzi : z i = x i - b - 1 := by simp [z, take, shift, hij]
  have hzj : z j = x j + b := by simp [z, take, shift, hij.symm]
  have hzg (k) : z (g k) = h := by simp [z, take, shift, hgi k, hgj k, hh k]
  have hstart : put z i = shift x i j b := by
    apply put_take_of_pos
    simp [shift, hij]
    omega
  have hend : put z j = shift x i j (b+1) := shift_succ x hij b
  let p (t : ℕ) : α :=
    if t = 0 then i else if ht : t ≤ r then g ⟨t-1, by omega⟩ else j
  have hp0 : p 0 = i := by simp [p]
  have hpend : p (r+1) = j := by simp [p]
  have hp_mid (t : ℕ) (ht : 0 < t) (ht' : t ≤ r) :
      p t = g ⟨t-1, by omega⟩ := by simp [p, ht.ne', ht']
  rw [← hstart, ← hend, ← hp0, ← hpend]
  apply route
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    rw [hp0, hp_mid 1 (by omega) (by omega), hzg]
    refine (hin _).trans_le (mul_le_mul_of_nonneg_left ?_ (hc i).le)
    rw [hzi]
    exact_mod_cast (show x i - a ≤ x i - b - 1 + 1 by omega)
  · by_cases htr : t = r
    · subst t
      rw [hpend, hp_mid r hr le_rfl, hzj, hzg]
      refine (mul_le_mul_of_nonneg_left ?_ (hc j).le).trans_lt (hout _)
      exact_mod_cast (show x j + b + 1 ≤ x j + a by omega)
    · rw [hp_mid t (by omega) (by omega), hp_mid (t+1) (by omega) (by omega), hzg, hzg]
      exact mul_lt_mul_of_pos_right (hg (show
        (⟨t-1, by omega⟩ : Fin r) < ⟨t+1-1, by omega⟩ from by
          change t-1 < t+1-1
          omega)) (by positivity)

def drain (x d : α → ℕ) (w : α) : α → ℕ :=
  fun i => (x i - d i) + (if i = w then ∑ k, d k else 0)

theorem drain_sum (x d : α → ℕ) (w : α) (hd : ∀ i, d i ≤ x i) :
    ∑ i, drain x d w i = ∑ i, x i := by
  simp only [drain, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hd i))

theorem run_drain {c : α → ℝ} (hc : ∀ i, 0 < c i) (x d : α → ℕ) (w : α)
    (hd : ∀ i, d i ≤ x i)
    (hp : ∀ i, 0 < d i → c w * ((∑ k, x k : ℕ) : ℝ) < c i) :
    Run c x (drain x d w) 0 := by
  have hs := drain_sum x d w hd
  apply redistribute hc x _ hs.symm
  intro i j hi hj
  have hi' : 0 < d i := by
    by_contra! h
    simp [drain, Nat.eq_zero_of_le_zero h] at hi
  have hj' : j = w := by
    by_contra h
    simp only [drain, h, if_false, Nat.add_zero] at hj
    exact (Nat.not_lt_of_ge (Nat.sub_le _ _)) hj
  subst j
  rw [hs]
  exact hp i hi'

def pool (w : α) (M : ℕ) : α → ℕ :=
  fun i => if i = w then M else 0

theorem pool_sum (w : α) (M : ℕ) : ∑ k, pool w M k = M := by
  simp [pool]


/- A block has m phases and r = m + 3 corridor boxes. In phase t, their extra
   occupancies are (24r)^(m-t). Each phase moves at least rD balls through the
   corridor, where D = (24r)^m. The next buffer is cheap enough to receive all
   of them and can feed the corridor after its height is lowered. -/
def width (m : ℕ) := m + 3
def gap (m : ℕ) := 24 * width m
def height (m t : ℕ) := gap m ^ (m-t)
def base (m : ℕ) := height m 0
def mass (m : ℕ) := 3 * width m * base m
def perPhase (m : ℕ) := width m * base m * (width m + 1)

abbrev Local (m : ℕ) := Fin (width m) ⊕ (Fin (m+1) ⊕ Bool)

def corridor {m : ℕ} (k : Fin (width m)) : Local m := .inl k
def buffer {m : ℕ} (t : Fin (m+1)) : Local m := .inr (.inl t)
def anchor (m : ℕ) : Local m := .inr (.inr true)
def waste (m : ℕ) : Local m := .inr (.inr false)

def anchorCost (m : ℕ) : ℝ := 10 * ((mass m : ℝ) + 1)
noncomputable def wasteCost (m : ℕ) : ℝ := 1 / ((mass m : ℝ) + 1)

noncomputable def cost (m : ℕ) : Local m → ℝ
  | .inl k => 2 - (k.val : ℝ) / (width m : ℝ)
  | .inr (.inl t) => 8 * (height m t.val : ℝ) / (base m : ℝ)
  | .inr (.inr true) => anchorCost m
  | .inr (.inr false) => wasteCost m

theorem width_pos (m : ℕ) : 0 < width m := by simp [width]

theorem height_pos (m t : ℕ) : 0 < height m t := by
  unfold height gap
  exact pow_pos (Nat.mul_pos (by decide) (width_pos m)) _

theorem base_pos (m : ℕ) : 0 < base m := height_pos m 0

theorem height_le (m t : ℕ) : height m t ≤ base m := by
  unfold height base
  have h : 0 < gap m := Nat.mul_pos (by decide) (width_pos m)
  exact Nat.pow_le_pow_right h (by omega)

theorem height_succ {m t : ℕ} (ht : t < m) :
    height m t = gap m * height m (t+1) := by
  have he : m-t = (m-(t+1))+1 := by omega
  exact (congrArg (gap m ^ ·) he).trans (pow_succ' _ _)

theorem corr_bounds {m : ℕ} (k : Fin (width m)) :
    1 ≤ cost m (corridor k) ∧ cost m (corridor k) ≤ 2 := by
  have hw : (0 : ℝ) < width m := by exact_mod_cast width_pos m
  have hk : (k.val : ℝ) < width m := by exact_mod_cast k.isLt
  change 1 ≤ 2 - (k.val : ℝ) / (width m : ℝ) ∧
    2 - (k.val : ℝ) / (width m : ℝ) ≤ 2
  constructor
  · have := (div_lt_iff₀ hw).2 (by simpa only [one_mul] using hk : (k.val : ℝ) < 1 * width m)
    linarith
  · have : 0 ≤ (k.val : ℝ) / (width m : ℝ) := by positivity
    linarith

theorem corr_anti (m : ℕ) : StrictAnti (fun k => cost m (corridor k)) := by
  intro i j hij
  have hw : (0 : ℝ) < width m := by exact_mod_cast width_pos m
  have h : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  change 2 - (j.val : ℝ) / width m < 2 - (i.val : ℝ) / width m
  linarith [div_lt_div_of_pos_right h hw]

theorem buffer_bounds {m : ℕ} (t : Fin (m+1)) :
    wasteCost m ≤ cost m (buffer t) ∧ cost m (buffer t) ≤ 8 := by
  have hd : (0 : ℝ) < base m := by exact_mod_cast base_pos m
  have hh : (1 : ℝ) ≤ height m t.val := by exact_mod_cast height_pos m t.val
  have hm : base m ≤ mass m := by
    have hw := width_pos m
    unfold mass
    calc
      base m = 1 * base m := by simp
      _ ≤ (3 * width m) * base m := Nat.mul_le_mul_right _ (by omega)
  change wasteCost m ≤ 8 * (height m t.val : ℝ) / base m ∧
    8 * (height m t.val : ℝ) / base m ≤ 8
  constructor
  · have hm' : (base m : ℝ) ≤ mass m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ mass m := by positivity
    unfold wasteCost
    apply (le_div_iff₀ hd).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (mass m : ℝ) + 1)).2
    nlinarith
  · have hh' : (height m t.val : ℝ) ≤ base m := by exact_mod_cast height_le m t.val
    exact (div_le_iff₀ hd).2 (by gcongr)

theorem waste_pos (m : ℕ) : 0 < wasteCost m := by unfold wasteCost; positivity

theorem waste_le_one (m : ℕ) : wasteCost m ≤ 1 := by
  unfold wasteCost
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (mass m : ℝ) + 1)).2
  simp

theorem cost_lower (m : ℕ) (i : Local m) : wasteCost m ≤ cost m i := by
  rcases i with k | (t | b)
  · exact (waste_le_one m).trans (corr_bounds k).1
  · exact (buffer_bounds t).1
  · cases b
    · exact le_rfl
    · have hm : (0 : ℝ) ≤ mass m := by positivity
      exact (waste_le_one m).trans (show 1 ≤ anchorCost m by unfold anchorCost; linarith)

theorem cost_pos (m : ℕ) (i : Local m) : 0 < cost m i :=
  (waste_pos m).trans_le (cost_lower m i)

def initial (m : ℕ) : Local m → ℕ
  | .inl _ => base m
  | .inr (.inl t) => if t.val = 0 then 2 * width m * base m else 0
  | .inr (.inr _) => 0

theorem initial_sum (m : ℕ) : ∑ k, initial m k = mass m := by
  simp only [Fintype.sum_sum_type, initial]
  change (∑ _ : Fin (width m), base m) +
    ((∑ t : Fin (m+1), if t.val = 0 then 2 * width m * base m else 0) +
      ∑ _ : Bool, (0 : ℕ)) = _
  have he (t : Fin (m+1)) : (t.val = 0) = (t = 0) := by
    apply propext
    exact ⟨fun h => Fin.ext h, fun h => by simp [h]⟩
  simp [he, mass, Nat.mul_assoc]
  ring

theorem setup (m : ℕ) :
    Run (cost m) (pool (anchor m) (mass m)) (initial m) 0 := by
  apply redistribute (cost_pos m)
  · rw [initial_sum, pool_sum]
  · intro i j hi hj
    have hai : i = anchor m := by
      by_contra hn
      simp [pool, hn] at hi
    have haj : j ≠ anchor m := by
      intro he
      subst j
      simp [initial, anchor] at hj
    have hbound : cost m j ≤ 8 := by
      rcases j with k | (t | b)
      · exact (corr_bounds k).2.trans (by norm_num)
      · exact (buffer_bounds t).2
      · cases b
        · exact (waste_le_one m).trans (by norm_num)
        · exact False.elim (haj rfl)
    subst i
    rw [initial_sum]
    have hm : (0 : ℝ) ≤ mass m := by positivity
    exact (mul_le_mul_of_nonneg_right hbound hm).trans_lt
      (show 8 * (mass m : ℝ) < anchorCost m by unfold anchorCost; linarith)

def Ready (m : ℕ) (t : Fin (m+1)) (x : Local m → ℕ) : Prop :=
  (∑ k, x k) = mass m ∧
  (∀ k, x (corridor k) = height m t.val) ∧
  x (buffer t) = (2 * width m - t.val) * base m ∧
  ∀ j : Fin (m+1), t < j → x (buffer j) = 0

theorem initial_ready (m : ℕ) : Ready m 0 (initial m) := by
  refine ⟨initial_sum m, fun _ => rfl, ?_, ?_⟩
  · simp [initial, buffer]
  · intro j hj
    have hn : j.val ≠ 0 := (show 0 < j.val from hj).ne'
    simp [initial, buffer, hn]

theorem phase {m t : ℕ} (ht : t < m) (x : Local m → ℕ)
    (hready : Ready m ⟨t, by omega⟩ x) :
    ∃ y, Ready m ⟨t+1, by omega⟩ y ∧ Run (cost m) x y (perPhase m) := by
  let src : Fin (m+1) := ⟨t, by omega⟩
  let dst : Fin (m+1) := ⟨t+1, by omega⟩
  have hsrcdst : src < dst := by
    change t < t+1
    omega
  have hne : buffer src ≠ buffer dst := by
    simpa [buffer] using hsrcdst.ne
  obtain ⟨hmass, hcorr, hsrc, hfresh⟩ := hready
  have hdst : x (buffer dst) = 0 := hfresh dst hsrcdst
  let a := (2 * width m - (t+1)) * base m
  have hsplit : x (buffer src) = a + base m := by
    rw [hsrc]
    have hw : t < 2 * width m := by unfold width; omega
    have he : 2 * width m - t = (2 * width m - (t+1)) + 1 := by omega
    change (2 * width m - t) * base m = _
    rw [he, Nat.add_mul, Nat.one_mul]
  have hale : width m * base m ≤ a := by
    exact Nat.mul_le_mul_right _ (by unfold width; omega)
  have ham : a ≤ mass m := by
    unfold a mass
    exact Nat.mul_le_mul_right _ (by omega)
  have hd : (0 : ℝ) < base m := by exact_mod_cast base_pos m
  have hh : (1 : ℝ) ≤ height m t := by exact_mod_cast height_pos m t
  have hrh : (height m t : ℝ) = 24 * (width m : ℝ) * (height m (t+1) : ℝ) := by
    exact_mod_cast (show height m t = 24 * width m * height m (t+1) from height_succ ht)
  have hin (k : Fin (width m)) :
      cost m (corridor k) * ((height m t : ℝ) + 1) <
        cost m (buffer src) * ((x (buffer src) - a : ℕ) : ℝ) := by
    rw [hsplit, Nat.add_sub_cancel_left]
    change _ < (8 * (height m t : ℝ) / (base m : ℝ)) * (base m : ℝ)
    rw [div_mul_cancel₀ _ hd.ne']
    linarith [mul_le_mul_of_nonneg_right (corr_bounds k).2 (by linarith :
      0 ≤ (height m t : ℝ) + 1)]
  have hout (k : Fin (width m)) :
      cost m (buffer dst) * ((x (buffer dst) + a : ℕ) : ℝ) <
        cost m (corridor k) * ((height m t : ℝ) + 1) := by
    rw [hdst, Nat.zero_add]
    have hA : (a : ℝ) ≤ 3 * (width m : ℝ) * (base m : ℝ) := by
      exact_mod_cast (show a ≤ 3 * width m * base m from ham)
    calc
      cost m (buffer dst) * (a : ℝ) ≤
          (8 * (height m (t+1) : ℝ) / (base m : ℝ)) *
            (3 * (width m : ℝ) * (base m : ℝ)) :=
        mul_le_mul_of_nonneg_left hA (cost_pos m _).le
      _ = height m t := by rw [hrh]; field_simp; ring
      _ < cost m (corridor k) * ((height m t : ℝ) + 1) := by
        linarith [mul_le_mul_of_nonneg_right (corr_bounds k).1 (by linarith :
          0 ≤ (height m t : ℝ) + 1)]
  let z := shift x (buffer src) (buffer dst) a
  have hrun : Run (cost m) x z (a * (width m + 1)) :=
    tunnel (cost_pos m) (width_pos m) corridor (corr_anti m) x hne
      (by simp [corridor, buffer]) (by simp [corridor, buffer]) a (height m t)
      (by omega) hcorr hin hout
  have hzmass : ∑ k, z k = mass m := (run_sum hrun).trans hmass
  have hzcorr (k : Fin (width m)) : z (corridor k) = height m t := by
    simpa [z, shift, corridor, buffer] using hcorr k
  have hlow : height m (t+1) ≤ height m t := by
    rw [height_succ ht]
    have hgap : 0 < gap m := Nat.mul_pos (by decide) (width_pos m)
    simpa using Nat.mul_le_mul_right (height m (t+1)) (show 1 ≤ gap m by omega)
  let d : Local m → ℕ := Sum.elim (fun _ => height m t - height m (t+1)) (fun _ => 0)
  have hdz : ∀ k, d k ≤ z k := by
    rintro (k | k)
    · change height m t - height m (t+1) ≤ z (corridor k)
      rw [hzcorr]
      exact Nat.sub_le _ _
    · exact Nat.zero_le _
  let y := drain z d (waste m)
  have hdrain : Run (cost m) z y 0 := by
    apply run_drain (cost_pos m) z d (waste m) hdz
    rintro (k | k) hk
    · rw [hzmass]
      change wasteCost m * (mass m : ℝ) < cost m (corridor k)
      refine lt_of_lt_of_le ?_ (corr_bounds k).1
      unfold wasteCost
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (mass m : ℝ) + 1)).2
      simp
    · exact False.elim ((lt_irrefl 0) hk)
  refine ⟨y, ⟨(run_sum hdrain).trans hzmass, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    change (z (corridor k) - (height m t - height m (t+1))) + _ = _
    have hkw : corridor k ≠ waste m := by simp [corridor, waste]
    rw [if_neg hkw, Nat.add_zero, hzcorr, Nat.sub_sub_self hlow]
  · change y (buffer dst) = a
    have hzero : x (.inr (.inl dst)) = 0 := hdst
    simp [y, drain, d, z, shift, buffer, waste, hzero]
  · intro k hk
    have hks : buffer k ≠ buffer src := by
      have hk' : src < k := hsrcdst.trans hk
      simpa [buffer] using hk'.ne'
    have hkd : buffer k ≠ buffer dst := by
      simpa [buffer] using hk.ne'
    have h0 := hfresh k (hsrcdst.trans hk)
    change y (buffer k) = 0
    have hyk : y (buffer k) = z (buffer k) := by simp [y, drain, d, buffer, waste]
    rw [hyk]
    simpa [z, shift, hks, hkd] using h0
  · apply (hrun.trans hdrain).weaken
    simpa [perPhase] using Nat.mul_le_mul_right (width m + 1) hale

theorem block (m : ℕ) :
    ∃ y, Run (cost m) (pool (anchor m) (mass m)) y (m * perPhase m) := by
  have aux (t : ℕ) (ht : t ≤ m) :
      ∃ y, Ready m ⟨t, by omega⟩ y ∧
        Run (cost m) (pool (anchor m) (mass m)) y (t * perPhase m) := by
    induction t with
    | zero => exact ⟨initial m, initial_ready m, by simpa using setup m⟩
    | succ t ih =>
      obtain ⟨x, hx, hr⟩ := ih (by omega)
      obtain ⟨y, hy, hrun⟩ := phase (by omega : t < m) x hx
      exact ⟨y, hy, by simpa [Nat.succ_mul] using hr.trans hrun⟩
  obtain ⟨y, _, h⟩ := aux m le_rfl
  exact ⟨y, h⟩


-- Each new block has a smaller price scale, so it can collect every extra
-- ball from the previous block and use them again.
abbrev Boxes (m g : ℕ) := Fin g × Local m

noncomputable def scale (m : ℕ) : ℝ :=
  wasteCost m / (anchorCost m * ((mass m : ℝ) + 1))

noncomputable def allCosts (m : ℕ) {g : ℕ} (i : Boxes m g) : ℝ :=
  scale m ^ i.1.val * cost m i.2

theorem scale_pos (m : ℕ) : 0 < scale m := by
  unfold scale anchorCost
  have := waste_pos m
  positivity

theorem allCosts_pos (m : ℕ) {g : ℕ} (i : Boxes m g) : 0 < allCosts m i :=
  mul_pos (pow_pos (scale_pos m) _) (cost_pos m _)

def liftCfg {m g : ℕ} (b : Fin g) (x : Local m → ℕ) (i : Boxes m g) : ℕ :=
  if i.1 = b then x i.2 else 0

theorem lift_sum {m g : ℕ} (b : Fin g) (x : Local m → ℕ) :
    ∑ i, liftCfg b x i = ∑ i, x i := by
  rw [Fintype.sum_prod_type]
  simp only [liftCfg]
  calc
    (∑ i : Fin g, ∑ j : Local m, if i = b then x j else 0) =
        ∑ i : Fin g, if i = b then ∑ j, x j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = b <;> simp [h]
    _ = _ := by simp

theorem lift_step {m g : ℕ} (b : Fin g) {x y : Local m → ℕ}
    (h : Step (cost m) x y) : Step (allCosts m) (liftCfg b x) (liftCfg b y) := by
  obtain ⟨i, j, hij, hpos, hlt, rfl⟩ := h
  refine ⟨(b, i), (b, j), by simpa using hij, by simpa [liftCfg] using hpos, ?_, ?_⟩
  · simpa [allCosts, liftCfg, mul_assoc] using
      mul_lt_mul_of_pos_left hlt (pow_pos (scale_pos m) b.val)
  · funext u
    rcases u with ⟨k, l⟩
    by_cases hk : k = b
    · subst k
      simp [liftCfg, put, take, Function.update_apply, Prod.mk.injEq]
    · simp [liftCfg, put, take, Function.update_apply, Prod.mk.injEq, hk]

theorem lift_path {m g : ℕ} (b : Fin g) {x y : Local m → ℕ} {L : ℕ}
    (h : Path (cost m) x y L) : Path (allCosts m) (liftCfg b x) (liftCfg b y) L := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (lift_step b h) ih

theorem lift_run {m g : ℕ} (b : Fin g) {x y : Local m → ℕ} {L : ℕ}
    (h : Run (cost m) x y L) : Run (allCosts m) (liftCfg b x) (liftCfg b y) L := by
  obtain ⟨a, hle, h⟩ := h
  exact ⟨a, hle, lift_path b h⟩

theorem reset {m g : ℕ} (b b' : Fin g) (hb : b'.val = b.val + 1)
    (x : Local m → ℕ) (hx : ∑ i, x i = mass m) :
    Run (allCosts m) (liftCfg b x) (liftCfg b' (pool (anchor m) (mass m))) 0 := by
  apply redistribute (allCosts_pos m)
  · rw [lift_sum, lift_sum, pool_sum, hx]
  · rintro ⟨i, k⟩ ⟨j, l⟩ hi hj
    have hi' : i = b := by
      by_contra hn
      simp [liftCfg, hn] at hi
    have hj' : j = b' := by
      by_contra hn
      simp [liftCfg, hn] at hj
    have hl' : l = anchor m := by
      by_contra hn
      simp [liftCfg, hj', pool, hn] at hj
    subst i
    subst j
    subst l
    rw [lift_sum, pool_sum]
    change scale m ^ b'.val * anchorCost m * (mass m : ℝ) <
      scale m ^ b.val * cost m k
    have ha : 0 < anchorCost m := by unfold anchorCost; positivity
    have hm : (0 : ℝ) < (mass m : ℝ) + 1 := by positivity
    have he : scale m * anchorCost m * (mass m : ℝ) =
        wasteCost m * ((mass m : ℝ) / ((mass m : ℝ) + 1)) := by
      unfold scale
      field_simp
    have hs : scale m * anchorCost m * (mass m : ℝ) < wasteCost m := by
      rw [he]
      have hlt : (mass m : ℝ) / ((mass m : ℝ) + 1) < 1 := by
        apply (div_lt_iff₀ hm).2
        simp
      simpa only [mul_one] using mul_lt_mul_of_pos_left hlt (waste_pos m)
    rw [hb, pow_succ, mul_assoc, mul_assoc]
    have hinner : scale m * (anchorCost m * (mass m : ℝ)) < wasteCost m := by
      simpa only [mul_assoc] using hs
    exact mul_lt_mul_of_pos_left (hinner.trans_le (cost_lower m k))
      (pow_pos (scale_pos m) _)

theorem many_blocks (m g : ℕ) (hg : 0 < g) :
    ∃ x : Boxes m g → ℕ,
      Run (allCosts m) (liftCfg ⟨0, hg⟩ (pool (anchor m) (mass m))) x
        (g * (m * perPhase m)) := by
  obtain ⟨y, hy⟩ := block m
  have hmass : ∑ i, y i = mass m := (run_sum hy).trans (pool_sum _ _)
  have aux (t : ℕ) (ht : t < g) :
      Run (allCosts m) (liftCfg ⟨0, hg⟩ (pool (anchor m) (mass m))) (liftCfg ⟨t, ht⟩ y)
        ((t+1) * (m * perPhase m)) := by
    induction t with
    | zero => simpa using lift_run (⟨0, hg⟩ : Fin g) hy
    | succ t ih =>
      let b : Fin g := ⟨t, by omega⟩
      let b' : Fin g := ⟨t+1, ht⟩
      have h := (ih b.isLt).trans (reset b b' rfl y hmass)
      simpa only [Nat.add_zero, Nat.succ_mul] using h.trans (lift_run b' hy)
  have hpred : g - 1 < g := by omega
  exact ⟨_, by simpa [Nat.sub_add_cancel (show 1 ≤ g by omega)] using aux (g-1) hpred⟩

theorem boxes_card (m g : ℕ) : Fintype.card (Boxes m g) = g * (2 * width m) := by
  change Fintype.card (Fin g × (Fin (width m) ⊕ (Fin (m+1) ⊕ Bool))) = _
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  unfold width
  ring

omit [Fintype α] in
theorem move_equiv {k : ℕ} (e : α ≃ Fin k) {c : α → ℝ} {x y : α → ℕ}
    (h : Step c x y) :
    OMA.S_mo_427623.Move (c ∘ e.symm) (fun i => x (e.symm i) + 1)
      (fun i => y (e.symm i) + 1) := by
  obtain ⟨i, j, hij, hi, hlt, rfl⟩ := h
  have hji : j ≠ i := hij.symm
  refine ⟨e i, e j, by simp, ?_, ?_⟩
  · simpa [put, take, hji] using hlt
  · ext v
    simp only [Function.update_apply]
    have he (k : α) : (v = e k) = (e.symm v = k) := by
      apply propext
      constructor
      · intro h
        simp [h]
      · intro h
        simpa using congrArg e h
    simp only [he, Equiv.symm_apply_apply]
    by_cases hj : e.symm v = j
    · simp [put, take, hj, hji]
    · by_cases hi' : e.symm v = i
      · simp [put, take, hi', hij, Nat.sub_add_cancel hi]
      · simp [put, take, hj, hi']

omit [Fintype α] in
theorem Path.sequence {c : α → ℝ} {x y : α → ℕ} {L : ℕ} (h : Path c x y L) :
    ∃ s : ℕ → α → ℕ, s 0 = x ∧ ∀ t < L, Step c (s t) (s (t+1)) := by
  induction h with
  | nil x => exact ⟨fun _ => x, rfl, by simp⟩
  | @cons x y z L h _ ih =>
    obtain ⟨s, hs, hsteps⟩ := ih
    let s' : ℕ → α → ℕ
      | 0 => x
      | t+1 => s t
    refine ⟨s', rfl, ?_⟩
    intro t ht
    cases t with
    | zero => simpa [s', hs] using h
    | succ t => exact hsteps t (by omega)

end Proof_S_mo_427623

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427623.main) := by
  intro h
  obtain ⟨lam, hlam, hbound⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt (25 * lam)
  let g := Proof_S_mo_427623.base m
  let r := Proof_S_mo_427623.width m
  let β := Proof_S_mo_427623.Boxes m g
  have hg : 0 < g := Proof_S_mo_427623.base_pos m
  have hr : 0 < r := Proof_S_mo_427623.width_pos m
  obtain ⟨x, L, hL, hpath⟩ := Proof_S_mo_427623.many_blocks m g hg
  obtain ⟨s, hs, hsteps⟩ := hpath.sequence
  let e := Fintype.equivFin β
  let s' (t : ℕ) (v : Fin (Fintype.card β)) := s t (e.symm v) + 1
  have hs' : (∑ i, s' 0 i) = 5 * (r * g) := by
    have he : (∑ i, s' 0 i) = ∑ j : β, (s 0 j + 1) := by
      symm
      apply Fintype.sum_equiv e
      intro j
      simp [s']
    rw [he]
    simp only [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hs, Proof_S_mo_427623.lift_sum, Proof_S_mo_427623.pool_sum,
      Proof_S_mo_427623.boxes_card]
    change 3 * r * g + g * (2 * r) = 5 * (r * g)
    ring
  have hle := hbound (Fintype.card β) (Proof_S_mo_427623.allCosts m ∘ e.symm)
    (fun i => Proof_S_mo_427623.allCosts_pos m _) L s'
    (fun t ht => Proof_S_mo_427623.move_equiv e (hsteps t ht))
  rw [hs'] at hle
  have hLower : m * (r * g)^2 ≤ L := by
    have hg' : g * (m * (r * g * r)) ≤ g * (m * Proof_S_mo_427623.perPhase m) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      change r * g * r ≤ r * g * (r + 1)
      exact Nat.mul_le_mul_left _ (by omega)
    have he : m * (r * g)^2 = g * (m * (r * g * r)) := by ring
    exact he ▸ hg'.trans hL
  have hLower' : (m : ℝ) * ((r : ℝ) * (g : ℝ))^2 ≤ (L : ℝ) := by
    exact_mod_cast hLower
  have hscaled := mul_lt_mul_of_pos_right hm
    (show 0 < ((r : ℝ) * (g : ℝ))^2 by
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      have hg' : (0 : ℝ) < g := by exact_mod_cast hg
      positivity)
  apply (not_lt_of_ge hLower') ?_
  refine hle.trans_lt ?_
  push_cast
  rw [show lam * (5 * ((r : ℝ) * (g : ℝ)))^2 =
    25 * lam * ((r : ℝ) * (g : ℝ))^2 by ring]
  exact hscaled
