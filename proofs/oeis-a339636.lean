import OMAStatements.S_oeis_a339636
/- Conjecture: Jeffrey Shallit, OEIS A339636. Statement: Sudharsan Rajendiran.
   Proof: Hermes (gpt-6.2-astra), via forced most-significant ternary digits. -/
namespace A339636Private
def A (m : ℕ) : ℚ := (23-20/(3:ℚ)^m)/27
def adj (m i : ℕ) : ℚ := if i < m then 1/(3:ℚ)^(m-i) else 0
def fx (i : ℕ) : ℚ := [3/20,9/20,7/20,1/20][i%4]!
def fy (i : ℕ) : ℚ := [7/20,1/20,3/20,9/20][i%4]!
def bx (i : ℕ) : ℚ := if 2 ≤ i%4 then 1 else 0
def byy (i : ℕ) : ℚ := 1-bx i
theorem cyc (i : ℕ) : 3*fx i = bx (i+1)+fx (i+1) ∧ 3*fy i = byy (i+1)+fy (i+1) := by
  have hh : i%4<4 := Nat.mod_lt _ (by decide)
  unfold byy bx fx fy; rw [Nat.add_mod i 1 4]; interval_cases h : i%4 <;> norm_num

theorem adjstep {m i : ℕ} : 3*adj m i = (if i+1=m then 1 else 0) + adj m (i+1) := by
  unfold adj
  by_cases h : i+1 < m
  · have h' : i < m := by omega
    have ne : i+1 ≠ m := by omega
    have e : m-i = (m-(i+1))+1 := by omega
    simp only [if_pos h',if_pos h,if_neg ne,zero_add,e,pow_succ]; field_simp
  · by_cases he : i+1=m
    · have h' : i < m := by omega
      have e : m-i=1 := by omega
      rw [if_pos h',if_pos he,if_neg h,e]; norm_num
    · have h' : ¬ i < m := by omega
      simp [h',h,he]
theorem Abounds {m : ℕ} (hm : 3 ≤ m) : 601/729 ≤ A m ∧ A m ≤ 23/27 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) hm
  norm_num at h
  unfold A; constructor <;> field_simp <;> linarith

theorem Abetter {m : ℕ} (hm : 7 ≤ m) : 50281/59049 ≤ A m := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) hm
  norm_num at h
  unfold A; field_simp; linarith
end A339636Private

namespace A339636Private
theorem force {m j : ℕ} (hm : m%4=3) (hj : 0 < j) {p q : ℚ}
    (hp : p=0 ∨ p=1) (hq : q=0 ∨ q=1)
    (hl : -(A m)/2 ≤ fx j-adj m j-p+(bx j-(if j=m then 1 else 0))-A m*(fy j-q+byy j))
    (hu : fx j-adj m j-p+(bx j-(if j=m then 1 else 0))-A m*(fy j-q+byy j) ≤ 1/2) :
    p=bx j-(if j=m then 1 else 0) ∧ q=byy j := by
  have ⟨hA, hB⟩ := Abounds (m := m) (by omega)
  have pos : 0 ≤ adj m j := by unfold adj; split <;> positivity
  -- Before m, its distance from this digit is at least 3, 2, 1, or 4,
  -- according to the phase of the four-digit cycle.
  have cap : adj m j ≤ 1 / (3 : ℚ) ^ (4 - (j % 4 + 1) % 4) := by
    unfold adj
    split_ifs with h
    · apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · positivity
  -- In the last phase, this sharper bound rules out the pair of digits (1, 1) away from m.
  have margin (r : j % 4 = 3) : 9 + 20 * adj m j < 11 * A m := by
    by_cases h : j < m
    · have ha := Abetter (m := m) (by omega)
      norm_num [r] at cap
      linarith
    · rw [adj, if_neg h]
      linarith
  by_cases atEnd : j = m
  · subst j
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      norm_num [fx, fy, bx, byy, adj, hm] at hl hu ⊢ <;> linarith
  · have hr := Nat.mod_lt j (by decide : 0 < 4)
    interval_cases phase : j % 4 <;>
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      norm_num [fx, fy, bx, byy, phase, atEnd] at hl hu cap margin ⊢ <;> linarith

end A339636Private

namespace A339636Private
def val : List ℕ → ℚ
  | [] => 0
  | d::w => ((d:ℚ)/2 + val w)/3
def W (w : List ℕ) := ∀ d ∈ w, d = 0 ∨ d = 2
theorem valBound {w} (hw : W w) : 0 ≤ val w ∧ val w ≤ 1/2 := by
  induction w with
  | nil => norm_num [val]
  | cons d w ih =>
    obtain ⟨hl,hu⟩ := ih (fun e he => hw e (List.mem_cons_of_mem _ he))
    rcases hw d (by simp) with rfl | rfl <;> simp only [val] <;> constructor <;> linarith

theorem encode (w : List ℕ) : ((Nat.ofDigits (3 : ℕ) w.reverse : ℕ) : ℚ) = 2*3^w.length*val w := by
  induction w with
  | nil => norm_num [val]
  | cons d w ih =>
    rw [Nat.ofDigits_reverse_cons]; simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; rw [ih]; simp only [List.length_cons,pow_succ,val]; ring

theorem normalList (w : List ℕ) (hw : W w) (hn : Nat.ofDigits 3 w.reverse ≠ 0) :
    ∃ v, W v ∧ ((Nat.ofDigits (3 : ℕ) w.reverse : ℕ) : ℚ) = 2*3^v.length*(1+val v) := by
  induction w with
  | nil => simp at hn
  | cons d w ih =>
    have hw' : W w := fun _ he => hw _ (List.mem_cons_of_mem _ he)
    rcases hw d (by simp) with rfl | rfl
    · rw [Nat.ofDigits_reverse_zero_cons] at hn ⊢; exact ih hw' hn
    · refine ⟨w,hw',?_⟩; rw [Nat.ofDigits_reverse_cons]; simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; rw [encode]; ring

theorem normalNat (n : ℕ) (hn : n ≠ 0) (hc : 1 ∉ Nat.digits 3 n) :
    ∃ v, W v ∧ (n : ℚ) = 2*3^v.length*(1+val v) := by
  have hw : W (Nat.digits 3 n).reverse := by
    intro d hd; simp only [List.mem_reverse] at hd
    have := Nat.digits_lt_base (by decide : 1 < 3) hd
    have h : d ≠ 1 := fun he => hc (he ▸ hd)
    omega
  simpa [Nat.ofDigits_digits] using normalList _ hw (by simpa [Nat.ofDigits_digits] using hn)
end A339636Private

namespace A339636Private
def dig (w : List ℕ) : ℚ := (w.headD 0 : ℚ)/2
theorem peel (w : List ℕ) : 3*val w = dig w + val w.tail := by
  cases w <;> simp [dig, val]
  ring
theorem digit01 {w : List ℕ} (hw : W w) : dig w=0 ∨ dig w=1 := by
  cases w with
  | nil => simp [dig]
  | cons d w => rcases hw d (by simp) with rfl|rfl <;> norm_num [dig]
theorem Wtail {w : List ℕ} (hw : W w) : W w.tail := by
  cases w with
  | nil => exact hw
  | cons d w => exact fun _ he => hw _ (List.mem_cons_of_mem _ he)
def Inv (m i : ℕ) (w v : List ℕ) := val w - A m*val v = fx i-adj m i-A m*fy i

theorem step {m i : ℕ} {w v} (hm : m%4=3) (hw : W w) (hv : W v) (hin : Inv m i w v) :
    dig v = byy (i+1) ∧ Inv m (i+1) w.tail v.tail := by
  have ⟨cx,cy⟩ := cyc i
  have ca := adjstep (m:=m) (i:=i)
  have pw := peel w; have pv := peel v
  have ⟨wl,wu⟩ := valBound (Wtail hw); have ⟨vl,vu⟩ := valBound (Wtail hv)
  have ha := (Abounds (m:=m) (by omega)).1
  have hpos : 0 ≤ A m := by linarith
  unfold Inv at hin ⊢
  have he : fx (i+1)-adj m (i+1)-dig w+(bx (i+1)-(if i+1=m then 1 else 0))-A m*(fy (i+1)-dig v+byy (i+1)) = val w.tail-A m*val v.tail := by
    linear_combination -3*hin - cx + (A m)*cy + ca + pw - (A m)*pv
  obtain ⟨hx,hy⟩ := force hm (Nat.zero_lt_succ i) (digit01 hw) (digit01 hv)
    (by rw [he]; nlinarith [mul_nonneg hpos (sub_nonneg.mpr vu)])
    (by rw [he]; nlinarith [mul_nonneg hpos vl])
  refine ⟨hy,?_⟩; rw [hx,hy] at he; linarith

theorem finish {m : ℕ} {w v} (hm : m%4=3) (hw : W w) (hv : W v) (hin : Inv m 0 w v) : False := by
  have all (i : ℕ) : Inv m i (w.drop i) (v.drop i) := by
    induction i with
    | zero => simpa using hin
    | succ i ih =>
      have h := (step hm (fun d hd => hw d (List.mem_of_mem_drop hd)) (fun d hd => hv d (List.mem_of_mem_drop hd)) ih).2
      simpa [List.tail_drop] using h
  let i := 4*v.length
  have hd := (step hm (fun d hd => hw d (List.mem_of_mem_drop hd)) (fun d hd => hv d (List.mem_of_mem_drop hd)) (all i)).1
  have h1 : v.drop i=[] := List.drop_eq_nil_of_le (by dsimp [i]; omega)
  have h2 : (i+1)%4=1 := by dsimp [i]; omega
  norm_num [h1,h2,dig,byy,bx] at hd
end A339636Private

namespace A339636Private
theorem align {a b : ℕ} {s t : ℚ} (hs : 1 ≤ s) (hs' : s ≤ 3/2) (ht : 1/2 < t) (ht' : t < 3) (h : (3:ℚ)^a*s=3^b*t) : a=b := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with hh|hh
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) (show a+1 ≤ b by omega)
    rw [pow_succ] at hp
    have pos : (0:ℚ) < 3^b := by positivity
    nlinarith [mul_nonneg (show (0:ℚ)≤3^a by positivity) (sub_nonneg.mpr hs'),mul_pos pos (sub_pos.mpr ht)]
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) (show b+1 ≤ a by omega)
    rw [pow_succ] at hp
    nlinarith [mul_nonneg (show (0:ℚ)≤3^a by positivity) (sub_nonneg.mpr hs), mul_pos (show (0:ℚ) < 3^b by positivity) (sub_pos.mpr ht')]

theorem root (k x y : ℕ) (hy : y ≠ 0) (cx : 1 ∉ Nat.digits 3 x) (cy : 1 ∉ Nat.digits 3 y)
    (he : x = (23 * 3^(4*k+3)-20)*y) : False := by
  let m := 4*k+3
  have hm : m%4=3 := by dsimp [m]; omega
  have p : 27 ≤ (3:ℕ)^m := by exact pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) (show 3 ≤ m by omega)
  have hn : 20 ≤ 23*3^m := by omega
  have hx : x ≠ 0 := by change x=(23*3^m-20)*y at he; rw [he]; exact Nat.mul_ne_zero (by omega) hy
  obtain ⟨w,hw,xv⟩ := normalNat x hx cx
  obtain ⟨v,hv,yv⟩ := normalNat y hy cy
  have er : (x:ℚ) = (23*3^m-20)*(y:ℚ) := by
    have e := congrArg (fun z : ℕ => (z:ℚ)) he
    change (x:ℚ) = (((23*3^m-20)*y:ℕ):ℚ) at e
    simpa only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_pow,Nat.cast_ofNat] using e
  have ea : 3^(m+3)*A m = 23*3^m-20 := by unfold A; rw [pow_add]; norm_num; field_simp
  rw [xv,yv,←ea] at er
  have eq : (3:ℚ)^w.length*(1+val w) = 3^(v.length+(m+3))*(A m*(1+val v)) := by rw [pow_add]; linarith only [er]
  have ⟨wl,wu⟩ := valBound hw; have ⟨vl,vu⟩ := valBound hv
  have ⟨al,au⟩ := Abounds (m:=m) (by omega)
  have hl := align (a:=w.length) (b:=v.length+(m+3)) (s:=1+val w) (t:=A m*(1+val v)) (by linarith) (by linarith) (by nlinarith [mul_nonneg (show 0 ≤ A m by linarith) vl]) (by nlinarith [mul_nonneg (show 0 ≤ A m by linarith) (sub_nonneg.mpr vu)]) eq
  rw [hl] at eq
  have en := mul_left_cancel₀ (show (3:ℚ)^(v.length+(m+3)) ≠ 0 by positivity) eq
  apply finish hm hw hv
  unfold Inv; norm_num [fx,fy,adj,show 0 < m by omega]; unfold A at en ⊢; field_simp at en ⊢; linarith
end A339636Private

theorem OMA.solution : type_of% @OMA.S_oeis_a339636.main := by
  intro k h
  obtain ⟨x,y,hy,hx,hc,he⟩ := h
  exact A339636Private.root k x y hy hx hc he
