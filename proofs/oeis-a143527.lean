import OMAStatements.S_oeis_a143527

-- Problem: oeis-a143527
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a143527.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A143527

open OMA.S_oeis_a143527

abbrev Pt := ℤ × ℤ

def v : ℕ → Pt
  | 0 => (1, 1)
  | r + 1 => let z := v r; (3*z.1 + 2*z.2, 4*z.1 + 3*z.2)

def u (r : ℕ) : Pt := ((v r).1 + (v r).2, 2*(v r).1 + (v r).2)

def det (x y : Pt) : ℤ := x.1*y.2 - x.2*y.1

def point (h s : ℤ) (r : ℕ) : Pt :=
  (h*(v r).1 + s*(u r).1, h*(v r).2 + s*(u r).2)

noncomputable def err (x : Pt) : ℝ := Real.sqrt 2 * x.1 - x.2

lemma rt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma rt_gt : 1 < Real.sqrt 2 := by nlinarith [rt_sq, Real.sqrt_nonneg 2]

lemma v_pos (r : ℕ) : 0 < (v r).1 ∧ (r:ℤ) < (v r).2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    simp only [v, Nat.cast_succ]
    constructor <;> omega

lemma u_pos (r : ℕ) : 0 < (u r).1 ∧ 0 < (u r).2 := by
  have h := v_pos r
  dsimp [u]
  constructor <;> omega

lemma v_norm (r : ℕ) : (v r).2^2 - 2*(v r).1^2 = -1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    dsimp [v]
    nlinarith only [ih]

lemma u_norm (r : ℕ) : (u r).2^2 - 2*(u r).1^2 = 1 := by
  dsimp [u]
  nlinarith only [v_norm r]

lemma basis_det (r : ℕ) : det (v r) (u r) = 1 := by
  dsimp [det,u]
  nlinarith only [v_norm r]

lemma v_step (r : ℕ) : v (r+1) = point 1 2 r := by
  ext <;> dsimp [v,point,u] <;> ring

lemma u_step (r : ℕ) : u (r+1) = point 2 5 r := by
  ext <;> dsimp [v,point,u] <;> ring

lemma det_point (h s : ℤ) (r : ℕ) : det (point h s r) (u r) = h := by
  have e := basis_det r
  dsimp [point,det] at *
  linear_combination h * e

lemma basis_expand (x : Pt) (r : ℕ) :
    point (det x (u r)) (det (v r) x) r = x := by
  have e := basis_det r
  dsimp [det] at e
  apply Prod.ext <;> dsimp [point,det]
  · linear_combination x.1 * e
  · linear_combination x.2 * e

lemma v_inv (r : ℕ) : err (v r) * (Real.sqrt 2 * (v r).1 + (v r).2) = 1 := by
  have e : ((v r).2:ℝ)^2 - 2*((v r).1:ℝ)^2 = -1 := by exact_mod_cast v_norm r
  dsimp [err]
  linear_combination ((v r).1:ℝ)^2 * rt_sq - e

lemma u_inv (r : ℕ) : (-err (u r)) * (Real.sqrt 2 * (u r).1 + (u r).2) = 1 := by
  have e : ((u r).2:ℝ)^2 - 2*((u r).1:ℝ)^2 = 1 := by exact_mod_cast u_norm r
  dsimp [err]
  linear_combination e - ((u r).1:ℝ)^2 * rt_sq

lemma v_err (r : ℕ) : 0 < err (v r) := by
  have h := v_pos r
  have a : (0:ℝ) < (v r).1 := by exact_mod_cast h.1
  have b : (0:ℝ) < (v r).2 := by exact_mod_cast (show 0 < (v r).2 by omega)
  exact pos_of_mul_pos_left (by rw [v_inv]; norm_num) (by positivity : 0 ≤ Real.sqrt 2 * (v r).1 + (v r).2)

lemma u_err (r : ℕ) : err (u r) < 0 := by
  have a : (0:ℝ) < (u r).1 := by exact_mod_cast (u_pos r).1
  have b : (0:ℝ) < (u r).2 := by exact_mod_cast (u_pos r).2
  have := pos_of_mul_pos_left (by rw [u_inv]; norm_num : 0 < -err (u r) * (Real.sqrt 2 * (u r).1 + (u r).2)) (by positivity)
  linarith

lemma u_small (r : ℕ) : (u r).1 * (-err (u r)) < 1 := by
  have a : (0:ℝ) < (u r).1 := by exact_mod_cast (u_pos r).1
  have b : (0:ℝ) < (u r).2 := by exact_mod_cast (u_pos r).2
  have c : ((u r).1:ℝ) < Real.sqrt 2 * (u r).1 + (u r).2 := by nlinarith [mul_pos (sub_pos.mpr rt_gt) a]
  rw [← u_inv r]
  simpa only [mul_comm] using mul_lt_mul_of_pos_right c (neg_pos.mpr (u_err r))

lemma det_err (x y : Pt) : (det x y : ℝ) = x.1 * (-err y) + y.1 * err x := by
  dsimp [det,err]
  push_cast
  ring

lemma cross_pos (r j : ℕ) : 1 ≤ det (v r) (u j) := by
  have a : (0:ℝ) < (v r).1 := by exact_mod_cast (v_pos r).1
  have b : (0:ℝ) < (u j).1 := by exact_mod_cast (u_pos j).1
  have hp : (0:ℝ) < det (v r) (u j) := by
    rw [det_err]
    exact add_pos (mul_pos a (neg_pos.mpr (u_err j))) (mul_pos b (v_err r))
  exact_mod_cast (show (0:ℤ) < det (v r) (u j) by exact_mod_cast hp)

noncomputable def num (q : ℕ) : ℤ := ⌊(q:ℝ)*Real.sqrt 2⌋
noncomputable def frac (q : ℕ) : ℝ := Int.fract ((q:ℝ)*Real.sqrt 2)
noncomputable def actual (q : ℕ) : Pt := (q, num q)
def chain (h n : ℕ) : Pt := point h (n % (2*h) : ℕ) (n / (2*h))
def avail (h q : ℕ) : Prop := 0 < q ∧ ∀ j, (h:ℤ) ≤ det (actual q) (u j)

lemma actual_err (q : ℕ) : err (actual q) = frac q := by
  change Real.sqrt 2 * (q:ℝ) - ↑⌊(q:ℝ)*Real.sqrt 2⌋ = (q:ℝ)*Real.sqrt 2 - ↑⌊(q:ℝ)*Real.sqrt 2⌋
  rw [mul_comm (Real.sqrt 2)]

lemma floor_at (x : Pt) (hq : 0 ≤ x.1) (he : 0 ≤ err x) (he' : err x < 1) :
    actual x.1.toNat = x := by
  apply Prod.ext
  · exact Int.toNat_of_nonneg hq
  · change ⌊(x.1.toNat:ℝ)*Real.sqrt 2⌋ = x.2
    rw [Int.floor_eq_iff]
    have castq : (x.1.toNat:ℝ) = (x.1:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq
    rw [castq]
    dsimp [err] at he he'
    constructor <;> linarith

lemma avail_one (q : ℕ) : avail 1 q ↔ 0 < q := by
  refine ⟨And.left, fun hq => ⟨hq, fun j => ?_⟩⟩
  have e : 0 ≤ err (actual q) := by rw [actual_err]; exact Int.fract_nonneg _
  have a : (0:ℝ) < (actual q).1 := by change (0:ℝ) < ((q:ℤ):ℝ); exact_mod_cast hq
  have b : (0:ℝ) < (u j).1 := by exact_mod_cast (u_pos j).1
  have h : (0:ℝ) < det (actual q) (u j) := by
    rw [det_err]
    exact add_pos_of_pos_of_nonneg (mul_pos a (neg_pos.mpr (u_err j))) (mul_nonneg b.le e)
  have hi : (0:ℤ) < det (actual q) (u j) := by exact_mod_cast h
  omega

lemma point_end (h : ℤ) (r : ℕ) : point h (2*h) r = point h 0 (r+1) := by
  rw [show point h 0 (r+1) = (h*(v (r+1)).1,h*(v (r+1)).2) by simp [point], v_step]
  ext <;> dsimp [point] <;> ring

lemma chain_at {h : ℕ} (hh : 0 < h) (r s : ℕ) (hs : s < 2*h) :
    chain h (s+2*h*r) = point h s r := by
  have hl : 0 < 2*h := by omega
  simp [chain,Nat.add_mul_div_left _ _ hl,Nat.div_eq_of_lt hs,Nat.mod_eq_of_lt hs]

lemma chain_step {h : ℕ} (hh : 0 < h) (n : ℕ) :
    chain h (n+1) = chain h n + u (n/(2*h)) := by
  let s := n % (2*h)
  let r := n / (2*h)
  have hs : s < 2*h := Nat.mod_lt _ (by omega)
  have hi : s + 2*h*r = n := Nat.mod_add_div _ _
  change chain h (n+1) = point h s r + u r
  by_cases hc : s+1 < 2*h
  · rw [show n+1 = (s+1)+2*h*r by omega, chain_at hh _ _ hc]
    ext <;> simp [point] <;> ring
  · have hz : (s:ℤ)+1 = 2*(h:ℤ) := by omega
    rw [show n+1 = 0+2*h*(r+1) by rw [Nat.mul_succ]; omega, chain_at hh _ _ (by omega)]
    push_cast
    rw [← point_end]
    ext <;> simp [point, ← hz] <;> ring

lemma chain_q_pos {h : ℕ} (hh : 0 < h) (n : ℕ) : 0 < (chain h n).1 := by
  unfold chain
  dsimp [point]
  exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hh) (v_pos _).1)
    (mul_nonneg (Int.natCast_nonneg _) (u_pos _).1.le)

lemma chain_increasing {h : ℕ} (hh : 0 < h) : StrictMono (fun n => (chain h n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [chain_step hh]
  exact lt_add_of_pos_right _ (u_pos _).1

lemma err_add (x y : Pt) : err (x+y) = err x + err y := by
  simp [err]; ring

lemma chain_decreasing {h : ℕ} (hh : 0 < h) : StrictAnti (fun n => err (chain h n)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [chain_step hh,err_add]
  exact add_lt_of_neg_right _ (u_err _)

lemma chain_err_pos {h : ℕ} (hh : 0 < h) (n : ℕ) : 0 < err (chain h n) := by
  let r := n / (2*h)
  let s := n % (2*h)
  have hs : s < 2*h := Nat.mod_lt _ (by omega)
  have hi : n < 0+2*h*(r+1) := by
    have := Nat.mod_add_div n (2*h)
    change n < 0+2*h*(n/(2*h)+1)
    rw [Nat.mul_succ]
    omega
  have he : err (chain h (0+2*h*(r+1))) < err (chain h n) := chain_decreasing hh hi
  rw [chain_at hh _ _ (by omega)] at he
  have hc : err (point h (0:ℕ) (r+1)) = (h:ℝ)*err (v (r+1)) := by
    simp [err,point]; ring
  rw [hc] at he
  exact lt_trans (mul_pos (by exact_mod_cast hh) (v_err _)) he

lemma chain_level {h : ℕ} (hh : 0 < h) (n j : ℕ) : (h:ℤ) ≤ det (chain h n) (u j) := by
  let r := n/(2*h)
  let s : ℤ := (n%(2*h):ℕ)
  have hs0 : 0 ≤ s := Int.natCast_nonneg _
  have hs : s ≤ 2*(h:ℤ) := by
    change ((n%(2*h):ℕ):ℤ) ≤ 2*(h:ℤ)
    exact_mod_cast (Nat.mod_lt n (show 0 < 2*h by omega)).le
  have e : 2 * det (chain h n) (u j) =
      (2*(h:ℤ)-s)*det (v r) (u j) + s*det (v (r+1)) (u j) := by
    change 2 * det (point h s r) (u j) = _
    rw [v_step]
    dsimp [det,point]
    ring
  nlinarith only [e, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (cross_pos r j)),
    mul_nonneg hs0 (sub_nonneg.mpr (cross_pos (r+1) j))]

lemma chain_eq_level (h n : ℕ) : det (chain h n) (u (n/(2*h))) = h := det_point _ _ _

lemma reaches_strip {h : ℕ} (hh : 0 < h) : ∃ n, err (chain h n) < 1 := by
  refine ⟨0+2*h*h, ?_⟩
  rw [chain_at hh _ _ (by omega)]
  have hp : (h:ℝ) < (v h).2 := by exact_mod_cast (v_pos h).2
  have hq : (0:ℝ) < (v h).1 := by exact_mod_cast (v_pos h).1
  have e : err (point h (0:ℕ) h) = (h:ℝ)*err (v h) := by simp [err,point]; ring
  rw [e, ← v_inv h]
  rw [mul_comm (err (v h))]
  apply mul_lt_mul_of_pos_right _ (v_err h)
  linarith [mul_pos (show 0 < Real.sqrt 2 by positivity) hq]

noncomputable def start (h : ℕ) : ℕ := by
  classical
  exact if hh : 0 < h then Nat.find (reaches_strip hh) else 0

lemma start_spec {h : ℕ} (hh : 0 < h) : err (chain h (start h)) < 1 := by
  classical
  simp only [start,dif_pos hh]
  exact Nat.find_spec (reaches_strip hh)

lemma start_le {h : ℕ} (hh : 0 < h) {n : ℕ} (he : err (chain h n) < 1) : start h ≤ n := by
  classical
  simp only [start,dif_pos hh]
  exact Nat.find_min' _ he

noncomputable def den (h k : ℕ) : ℕ := (chain h (start h+k)).1.toNat

lemma den_actual {h : ℕ} (hh : 0 < h) (k : ℕ) : actual (den h k) = chain h (start h+k) := by
  apply floor_at _ (chain_q_pos hh _).le (chain_err_pos hh _).le
  exact lt_of_le_of_lt ((chain_decreasing hh).antitone (Nat.le_add_right (start h) k)) (start_spec hh)

lemma den_avail {h : ℕ} (hh : 0 < h) (k : ℕ) : avail h (den h k) := by
  have e := den_actual hh k
  have q := congrArg Prod.fst e
  change (den h k:ℤ) = _ at q
  refine ⟨by have := chain_q_pos hh (start h+k); omega, fun j => ?_⟩
  rw [e]
  exact chain_level hh _ _

lemma integral_line {w x : Pt} {r : ℕ} (hd : det w (u r) = det x (u r)) :
    ∃ c : ℤ, w.1 = x.1 + c*(u r).1 ∧ w.2 = x.2 + c*(u r).2 := by
  have ew := basis_expand w r
  have ex := basis_expand x r
  rw [hd] at ew
  refine ⟨det (v r) w - det (v r) x, ?_, ?_⟩
  · have a := congrArg Prod.fst ew
    have b := congrArg Prod.fst ex
    dsimp [point] at a b
    linear_combination b-a
  · have a := congrArg Prod.snd ew
    have b := congrArg Prod.snd ex
    dsimp [point] at a b
    linear_combination b-a

lemma exclude_earlier {h n q : ℕ} (hh : 0 < h) (hq : avail h q)
    (he : err (actual q) < err (chain h n)) :
    (chain h (n+1)).1 ≤ (q:ℤ) := by
  let x := chain h n
  let w := actual q
  let r := n/(2*h)
  change err w < err x at he
  have hd : det x (u r) = (h:ℤ) := chain_eq_level h n
  have hb : (0:ℝ) < (u r).1 := by exact_mod_cast (u_pos r).1
  have hu := neg_pos.mpr (u_err r)
  rw [chain_step hh]
  change x.1 + (u r).1 ≤ w.1
  by_contra! hlt
  have hqr : (w.1:ℝ) < (x.1:ℝ) + (u r).1 := by exact_mod_cast hlt
  have hdet : (det w (u r):ℝ) < (det x (u r):ℝ) + 1 := by
    rw [det_err w, det_err x]
    nlinarith only [mul_lt_mul_of_pos_right hqr hu, mul_lt_mul_of_pos_left he hb, u_small r]
  have hd' : det w (u r) < det x (u r) + 1 := by exact_mod_cast hdet
  have low := hq.2 r
  change (h:ℤ) ≤ det w (u r) at low
  obtain ⟨c,eq1,eq2⟩ := integral_line (show det w (u r) = det x (u r) by omega)
  have hc : c ≤ 0 := by
    by_contra! hc
    have hc' : 0 ≤ c-1 := by omega
    nlinarith only [eq1,hlt,mul_nonneg hc' (u_pos r).1.le]
  have er : err w = err x + (c:ℝ)*err (u r) := by
    unfold err
    rw [eq1,eq2]
    push_cast
    ring
  have hc' : (c:ℝ) ≤ 0 := by exact_mod_cast hc
  linarith [mul_nonneg_of_nonpos_of_nonpos hc' (u_err r).le]

lemma den_next {h : ℕ} (hh : 0 < h) (k : ℕ) :
    IsLeast {q | avail h q ∧ frac q < frac (den h k)} (den h (k+1)) := by
  refine ⟨⟨den_avail hh _, ?_⟩, ?_⟩
  · rw [← actual_err, ← actual_err, den_actual hh, den_actual hh]
    exact chain_decreasing hh (by omega)
  · intro q hq
    obtain ⟨aq,eq⟩ := hq
    rw [← actual_err, ← actual_err, den_actual hh] at eq
    have bound := exclude_earlier hh aq eq
    have e := congrArg Prod.fst (den_actual hh (k+1))
    change (den h (k+1):ℤ) = _ at e
    rw [Nat.add_assoc] at bound
    omega

lemma num_ge (q : ℕ) : (q:ℤ) ≤ num q := by
  apply Int.le_floor.mpr
  have hq : (0:ℝ) ≤ q := by positivity
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr rt_gt.le) hq]

lemma den_first {h : ℕ} (hh : 0 < h) : IsLeast {q | avail h q} (den h 0) := by
  refine ⟨den_avail hh _, ?_⟩
  intro q (aq : avail h q)
  cases hs : start h with
  | zero =>
    have e := aq.2 0
    change (h:ℤ) ≤ (q:ℤ)*3-num q*2 at e
    have a := num_ge q
    simp [den,hs,chain,point,v]
    omega
  | succ t =>
    have e : ¬ err (chain h t) < 1 := fun he => by have := start_le hh he; omega
    have he : err (actual q) < err (chain h t) := by
      rw [actual_err]
      exact lt_of_lt_of_le (Int.fract_lt_one _) (le_of_not_gt e)
    have bound := exclude_earlier hh aq he
    have de := congrArg Prod.fst (den_actual hh 0)
    change (den h 0:ℤ) = _ at de
    rw [hs, Nat.add_zero] at de
    omega

lemma edge_det_next (w : Pt) (r : ℕ) :
    det w (u (r+1)) = 5*det w (u r) - 2*det (v r) w := by
  rw [u_step]
  dsimp [point,det]
  ring

lemma edge_det_prev (w : Pt) (r : ℕ) :
    det w (u r) = det w (u (r+1)) + 2*det (v (r+1)) w := by
  rw [v_step,u_step]
  dsimp [point,det]
  ring

lemma chain_represent {h q r : ℕ} (hh : 0 < h) (ha : avail h q)
    (he : det (actual q) (u r) = (h:ℤ)) : ∃ n, chain h n = actual q := by
  let w := actual q
  let s := det (v r) w
  have top := ha.2 (r+1)
  rw [edge_det_next,he] at top
  have hi : s ≤ 2*(h:ℤ) := by dsimp [s,w]; omega
  have lo : 0 ≤ s := by
    cases r with
    | zero =>
      change 0 ≤ 1 * num q - 1 * (q:ℤ)
      linarith [num_ge q]
    | succ t =>
      have e := ha.2 t
      rw [edge_det_prev _ t,he] at e
      change 0 ≤ det (v (t+1)) (actual q)
      omega
  have eb : point h s r = w := by simpa only [he] using basis_expand (actual q) r
  by_cases eq : s = 2*(h:ℤ)
  · refine ⟨0+2*h*(r+1), ?_⟩
    rw [chain_at hh _ _ (by omega)]
    simpa only [eq, Nat.cast_zero, point_end] using eb
  · refine ⟨s.toNat+2*h*r, ?_⟩
    rw [chain_at hh _ _ (by omega), Int.toNat_of_nonneg lo]
    exact eb

lemma avail_succ {h : ℕ} (hh : 0 < h) (q : ℕ) :
    avail (h+1) q ↔ avail h q ∧ q ∉ Set.range (den h) := by
  constructor
  · intro aq
    refine ⟨⟨aq.1, fun j => by have := aq.2 j; omega⟩, ?_⟩
    rintro ⟨k,rfl⟩
    have e := aq.2 ((start h+k)/(2*h))
    rw [den_actual hh,chain_eq_level] at e
    omega
  · rintro ⟨aq,hr⟩
    refine ⟨aq.1, fun j => ?_⟩
    by_contra! bad
    have low := aq.2 j
    have eq : det (actual q) (u j) = (h:ℤ) := by omega
    obtain ⟨n,he⟩ := chain_represent hh aq eq
    have inband : err (chain h n) < 1 := by rw [he,actual_err]; exact Int.fract_lt_one _
    have hm := start_le hh inband
    apply hr
    refine ⟨n-start h, ?_⟩
    unfold den
    rw [Nat.add_sub_of_le hm, he]
    simp [actual]

lemma den_step {h : ℕ} (hh : 0 < h) (k : ℕ) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a^2 - 2*b^2 = 1 ∧
      num (den h (k+1)) - num (den h k) = a ∧
      (den h (k+1):ℤ) - (den h k:ℤ) = b ∧
      (den h k:ℤ)*num (den h (k+1)) - num (den h k)*(den h (k+1):ℤ) = (h:ℤ) := by
  let r := (start h+k)/(2*h)
  refine ⟨(u r).2,(u r).1,(u_pos r).2,(u_pos r).1,u_norm r,?_⟩
  have en : actual (den h (k+1)) = actual (den h k) + u r := by
    rw [den_actual hh,den_actual hh,← Nat.add_assoc,chain_step hh]
  have eq := congrArg Prod.fst en
  have ep := congrArg Prod.snd en
  change (den h (k+1):ℤ) = (den h k:ℤ) + (u r).1 at eq
  change num (den h (k+1)) = num (den h k) + (u r).2 at ep
  refine ⟨by omega, by omega, ?_⟩
  have e : det (actual (den h k)) (u r) = (h:ℤ) := by rw [den_actual hh]; exact chain_eq_level _ _
  change (den h k:ℤ)*(u r).2 - num (den h k)*(u r).1 = _ at e
  rw [eq,ep]
  linear_combination e

theorem upper_pell_convergent (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hp : a ^ 2 - 2 * b ^ 2 = 1) :
    ∃ j : ℕ, (a : ℝ) / b = (GenContFract.of (Real.sqrt 2)).convs j ∧
      Real.sqrt 2 < (a : ℝ) / b := by
  let q := Rat.divInt a b
  have hcast : (q : ℝ) = (a : ℝ) / b := Rat.cast_divInt a b
  have hd : (q.den : ℤ) ≤ b := Int.le_of_dvd hb (Rat.den_dvd a b)
  have hdr : (q.den : ℝ) ≤ b := by exact_mod_cast hd
  have hdpos : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hp' : (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 = 1 := by exact_mod_cast hp
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsum : 0 < (a : ℝ) + Real.sqrt 2 * b := by positivity
  have fac : ((a : ℝ) - Real.sqrt 2 * b) * (a + Real.sqrt 2 * b) = 1 := by
    calc
      _ = (a : ℝ) ^ 2 - (Real.sqrt 2) ^ 2 * b ^ 2 := by ring
      _ = 1 := by rw [hs, hp']
  have hgap : 0 < (a : ℝ) - Real.sqrt 2 * b := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hsum.le]
  have habove : Real.sqrt 2 < (a : ℝ) / b := (lt_div_iff₀ hbr).2 (by linarith)
  have hsum2 : 2 * (b : ℝ) < a + Real.sqrt 2 * b := by
    nlinarith [mul_pos (sub_pos.mpr hs1) hbr]
  have hbound := mul_lt_mul_of_pos_left hsum2 hgap
  rw [fac] at hbound
  have leg : |Real.sqrt 2 - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [hcast, abs_of_neg (sub_neg.mpr habove), neg_sub]
    apply lt_of_lt_of_le (b := 1 / (2 * (b : ℝ) ^ 2))
    · apply (lt_div_iff₀ (by positivity)).2
      calc
        _ = ((a : ℝ) - Real.sqrt 2 * b) * (2 * b) := by field_simp
        _ < 1 := hbound
    · apply one_div_le_one_div_of_le (by positivity)
      gcongr
  obtain ⟨j, hj⟩ := Real.exists_convs_eq_rat leg
  exact ⟨j, hcast.symm.trans hj.symm, habove⟩

open OMA.S_oeis_a143527

theorem array_from_layers
    (avail : ℕ → ℕ → Prop) (den : ℕ → ℕ → ℕ)
    (base : ∀ q, avail 1 q ↔ 0 < q)
    (first : ∀ {h}, 0 < h → IsLeast {q | avail h q} (den h 0))
    (next' : ∀ {h}, 0 < h → ∀ k, IsLeast {q | avail h q ∧
      Int.fract ((q : ℝ) * Real.sqrt 2) < Int.fract ((den h k : ℝ) * Real.sqrt 2)}
      (den h (k + 1)))
    (advance : ∀ {h}, 0 < h → ∀ q, avail (h + 1) q ↔ avail h q ∧ q ∉ Set.range (den h))
    (step : ∀ {h}, 0 < h → ∀ k, ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ^ 2 - 2 * b ^ 2 = 1 ∧
      ⌊(den h (k + 1) : ℝ) * Real.sqrt 2⌋ - ⌊(den h k : ℝ) * Real.sqrt 2⌋ = a ∧
      (den h (k + 1) : ℤ) - (den h k : ℤ) = b ∧
      (den h k : ℤ) * ⌊(den h (k + 1) : ℝ) * Real.sqrt 2⌋ -
        ⌊(den h k : ℝ) * Real.sqrt 2⌋ * (den h (k + 1) : ℤ) = (h : ℤ))
    (upper : ∀ (a b : ℤ), 0 < a → 0 < b → a ^ 2 - 2 * b ^ 2 = 1 →
      ∃ j : ℕ, (a : ℝ) / b = (GenContFract.of (Real.sqrt 2)).convs j ∧ Real.sqrt 2 < (a : ℝ) / b) :
    (∀ m k : ℕ, ∃ j : ℕ, ratio m k = (GenContFract.of (Real.sqrt 2)).convs j ∧
      Real.sqrt 2 < ratio m k) ∧
    ∀ m k : ℕ, (D m k : ℤ) * N m (k + 1) - N m k * D m (k + 1) = m + 1 := by
  have hr (m : ℕ) (hh : ∀ q, (0 < q ∧ q ∉ used m) ↔ avail (m + 1) q) :
      row (used m) = den (m + 1) := by
    funext k
    induction k with
    | zero =>
      have hs : {q : ℕ | 0 < q ∧ q ∉ used m} = {q | avail (m + 1) q} := Set.ext hh
      simpa only [row, hs] using (first (Nat.zero_lt_succ m)).csInf_eq
    | succ k ih =>
      have hs : {q : ℕ | 0 < q ∧ q ∉ used m ∧
          Int.fract ((q : ℝ) * Real.sqrt 2) < Int.fract ((den (m + 1) k : ℝ) * Real.sqrt 2)} =
          {q | avail (m + 1) q ∧
          Int.fract ((q : ℝ) * Real.sqrt 2) < Int.fract ((den (m + 1) k : ℝ) * Real.sqrt 2)} := by
        ext q
        simp only [Set.mem_ofPred_eq, ← and_assoc, hh]
      simpa only [row, ih, hs] using (next' (Nat.zero_lt_succ m) k).csInf_eq
  have hu (m : ℕ) : ∀ q, (0 < q ∧ q ∉ used m) ↔ avail (m + 1) q := by
    induction m with
    | zero => intro q; simpa [used] using (base q).symm
    | succ m ih =>
      intro q
      rw [advance (Nat.zero_lt_succ m) q, ← ih q, used, hr m ih]
      simp only [Set.mem_union, not_or, and_assoc]
  have hD (m k : ℕ) : D m k = den (m + 1) k := congrFun (hr m (hu m)) k
  constructor
  · intro m k
    obtain ⟨a, b, ha, hb, hp, hn, hd, _⟩ := step (Nat.zero_lt_succ m) k
    obtain ⟨j, hj, hgt⟩ := upper a b ha hb hp
    have hratio : ratio m k = (a : ℝ) / b := by
      simp only [ratio, N, hD, hn, hd]
    exact ⟨j, hratio.trans hj, hratio ▸ hgt⟩
  · intro m k
    obtain ⟨a, b, _, _, _, _, _, ht⟩ := step (Nat.zero_lt_succ m) k
    simpa only [N, hD, Nat.cast_succ] using ht

end A143527

theorem OMA.solution : type_of% @OMA.S_oeis_a143527.main :=
  A143527.array_from_layers A143527.avail A143527.den A143527.avail_one
    A143527.den_first A143527.den_next A143527.avail_succ A143527.den_step
    A143527.upper_pell_convergent
