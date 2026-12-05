import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1

-- Credit: @YOHSUKE-TAKAHASHI
namespace OMA.R_mse_4815847_R1_H2_R2_H1_R1_H2_R1
open Finset OMA.S_mse_4815847

def H1 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 0 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (5*b < 3*a ∧ 2*a < 5*b) →
    2*b < a → a*(n:ℤ)+b*((n:ℤ)/2-3) ≤ d → d < a*((n:ℤ)-2)+b*((n:ℤ)/2+2) →
    3*a < 7*b →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

def H2 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 0 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (5*b < 3*a ∧ 2*a < 5*b) →
    2*b < a → a*(n:ℤ)+b*((n:ℤ)/2-3) ≤ d → d < a*((n:ℤ)-2)+b*((n:ℤ)/2+2) →
    7*b ≤ 3*a → n < 700 →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

open Finset

/- At the strict integer endpoint the earlier positive mass fits in five rectangles. -/
set_option maxHeartbeats 8000000 in
theorem strict_two (m : ℕ) (hm : 151 ≤ m) :
    (∑ p ∈ entries (2*m), if 2*p.1+p.2 < 5*m-2 then (p.1.choose p.2:ℚ) else -(p.1.choose p.2:ℚ)) < 0 := by
  classical
  let weight (p : ℕ×ℕ) := p.1.choose p.2
  let W (s : Finset (ℕ×ℕ)) := ∑ p ∈ s, weight p
  let flip (p : ℕ×ℕ) : ℕ×ℕ := (p.1,p.1-p.2)
  have entry {n : ℕ} {p : ℕ×ℕ} : p ∈ entries n ↔ p.1 ≤ n ∧ 0 < p.2 ∧ p.2 < p.1 := by
    simp only [entries,mem_filter,mem_product,mem_range]; omega
  have flip_mem {n : ℕ} {p : ℕ×ℕ} (h : p ∈ entries n) : flip p ∈ entries n := by
    simp only [entry,flip] at *; omega
  have flip_flip {n : ℕ} {p : ℕ×ℕ} (h : p ∈ entries n) : flip (flip p)=p := by
    apply Prod.ext
    · rfl
    · simp only [flip]; have := entry.mp h; omega
  have flip_w {n : ℕ} {p : ℕ×ℕ} (h : p ∈ entries n) : weight (flip p) = weight p := by
    change p.1.choose (p.1-p.2) = p.1.choose p.2
    exact Nat.choose_symm (by have := entry.mp h; omega)
  have flip_sum_nat (n : ℕ) (f : ℕ×ℕ → ℕ) :
      (∑ p ∈ entries n, f (flip p)) = ∑ p ∈ entries n, f p := by
    apply sum_nbij' flip flip
    all_goals first | (intro p hp; exact flip_mem hp) | (intro p hp; exact flip_flip hp) | (intros; rfl)
  have flip_sum_rat (n : ℕ) (f : ℕ×ℕ → ℚ) :
      (∑ p ∈ entries n, f (flip p)) = ∑ p ∈ entries n, f p := by
    apply sum_nbij' flip flip
    all_goals first | (intro p hp; exact flip_mem hp) | (intro p hp; exact flip_flip hp) | (intros; rfl)
  have w_mono {s t : Finset (ℕ×ℕ)} (h : s ⊆ t) : W s ≤ W t :=
    sum_le_sum_of_subset h
  have w_union (s t : Finset (ℕ×ℕ)) : W (s ∪ t) ≤ W s + W t := by
    have e : W (s ∪ t)+W (s ∩ t)=W s+W t := Finset.sum_union_inter
    omega

  -- In coordinates (x,y)=(k,r-k), the sum over a rectangle omits one from
  -- the binomial coefficient two rows beyond its far corner.
  have rectangle (u v : ℕ) :
      (∑ p ∈ (range (u+1)) ×ˢ (range (v+1)), (p.1+p.2).choose p.1) + 1 =
      (u+v+2).choose (u+1) := by
    rw [sum_product]
    have col (x : ℕ) : (∑ y ∈ range (v+1), (x+y).choose x) = (v+x+1).choose (x+1) := by
      simpa only [Nat.add_comm x] using Nat.sum_range_add_choose v x
    simp only [col]
    induction u with
    | zero =>
      simp only [Nat.zero_add,range_one,sum_singleton,Nat.add_zero]
      simp
    | succ u ih =>
      rw [sum_range_succ]
      have step := Nat.choose_succ_succ (u+v+2) (u+1)
      have e : (v+(u+1)+1)=(u+v+2) := by omega
      rw [e]
      have sym : (u+v+2).choose (u+1+1) = (u+v+2).choose (u+2) := rfl
      simpa only [show u+1+v+2=(u+v+2)+1 by omega, Nat.choose_succ_succ] using
        (show (∑ x ∈ range (u+1), (v+x+1).choose (x+1)) + (u+v+2).choose (u+1+1)+1 =
          (u+v+2).choose (u+1)+(u+v+2).choose (u+1+1) by omega)

  have move_inward (r k l : ℕ) (h : k ≤ l) (hx : k+l ≤ r) : r.choose k ≤ r.choose l := by
    have mono (u v : ℕ) (uv : u ≤ v) (vr : v ≤ r/2) : r.choose u ≤ r.choose v := by
      induction uv with
      | refl => rfl
      | step uv ih =>
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    by_cases mid : l ≤ r/2
    · exact mono k l h mid
    · rw [← Nat.choose_symm (show l ≤ r by omega)]
      exact mono k (r-l) (by omega) (by omega)

  let band (R q h : ℕ) := (entries R).filter fun p =>
    q ≤ p.2+(h+1)*(R-p.1) ∧ p.2+h*(R-p.1) ≤ q

  have band_bound (R q h : ℕ) (hq : 2*q ≤ R) :
      W (band R q h) + 1 ≤ (R+2).choose (q+1) := by
    let A := band R q h
    let f (p : ℕ×ℕ) := let x := p.2+h*(R-p.1); (x,p.1-x)
    have facts (p : ℕ×ℕ) (hp : p∈A) :
        p.1 ≤ R ∧ p.2 ≤ (f p).1 ∧ (f p).1 ≤ p.1 ∧ (f p).1 ≤ q ∧ (f p).2 ≤ R-q ∧
        p.1.choose p.2 ≤ p.1.choose (f p).1 := by
      obtain ⟨he,lo,hi⟩ := mem_filter.mp hp
      obtain ⟨hr,_,hk⟩ := entry.mp he
      dsimp [f]
      rw [Nat.add_mul,one_mul] at lo
      have inn : p.2+h*(R-p.1) ≤ p.1 ∧ p.1-(p.2+h*(R-p.1)) ≤ R-q := by
        by_cases hz : h=0
        · simp [hz] at *; omega
        · have g := Nat.mul_le_mul_right (R-p.1) (show 1 ≤ h by omega)
          simp only [one_mul] at g
          omega
      refine ⟨hr,by omega,inn.1,hi,inn.2,?_⟩
      by_cases hz : h=0
      · simp [hz]
      · have g := Nat.mul_le_mul_right (R-p.1) (show 1 ≤ h by omega)
        simp only [one_mul] at g
        exact move_inward _ _ _ (by omega) (by omega)
    have inj : ∀ p ∈ A, ∀ z ∈ A, f p = f z → p=z := by
      intro p hp z hz eq
      have gp := facts p hp; have gz := facts z hz
      have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq
      dsimp [f] at a b gp gz
      have er : p.1=z.1 := by omega
      apply Prod.ext er; rw [er] at a; omega
    have sub : A.image f ⊆ (range (q+1)) ×ˢ (range (R-q+1)) := by
      intro p hp; obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      have h := facts z hz; simp only [mem_product,mem_range]; omega
    let g (p : ℕ×ℕ) := (p.1+p.2).choose p.1
    have mass : W A ≤ ∑ p ∈ A.image f, g p := by
      rw [sum_image inj]
      apply sum_le_sum
      intro p hp
      have hs := facts p hp
      have er : (f p).1+(f p).2=p.1 := by dsimp [f] at hs ⊢; omega
      simpa only [weight,g,er] using hs.2.2.2.2.2
    have upper : (∑ p ∈ A.image f, g p) ≤ ∑ p ∈ (range (q+1)) ×ˢ (range (R-q+1)), g p :=
      sum_le_sum_of_subset sub
    have box := rectangle q (R-q)
    rw [show q+(R-q)+2=R+2 by omega] at box
    change (∑ p ∈ (range (q+1)) ×ˢ (range (R-q+1)), g p)+1=_ at box
    change W A+1 ≤ _
    omega
  let mirror (n : ℕ) (s : Finset (ℕ×ℕ)) := (entries n).filter fun p => flip p ∈ s
  have mirror_w (n : ℕ) (s : Finset (ℕ×ℕ)) (hs : s ⊆ entries n) : W (mirror n s) = W s := by
    classical
    let g (p : ℕ×ℕ) := if p ∈ s then weight p else 0
    have e := flip_sum_nat n g
    rw [show W (mirror n s) = ∑ p ∈ entries n, g (flip p) by
      unfold W mirror
      rw [sum_filter]
      apply sum_congr rfl; intro p hp
      simp only [g,flip_w hp]]
    rw [e]
    change (∑ p ∈ entries n, if p ∈ s then weight p else 0) = _
    rw [← sum_filter]
    have eq : (entries n).filter (· ∈ s) = s := by ext p; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hs h,h⟩⟩
    rw [eq] <;> rfl

  let L (m : ℕ) (p : ℕ×ℕ) := 2*p.1+p.2 < 5*m-2
  let n := 2*m
  let R := 2*m-2
  let A := band R (m-3) 2
  let B := band R (m-2) 1
  let C := band R (m-1) 0
  let lo := (entries n).filter fun p => L m p ∧ L m (flip p)
  let hi := (entries n).filter fun p => ¬L m p ∧ ¬L m (flip p)
  have sub : lo ⊆ A ∪ B ∪ C ∪ mirror n B ∪ mirror n A := by
    intro p hp
    obtain ⟨he,hlo,hflip⟩ := mem_filter.mp hp
    have hentry := entry.mp he
    dsimp [L,flip,n] at hlo hflip hentry
    simp only [A,B,C,band,mirror,mem_union,mem_filter,entry,flip,R,n]
    omega
  have a := band_bound R (m-3) 2 (by dsimp [R]; omega)
  have b := band_bound R (m-2) 1 (by dsimp [R]; omega)
  have c := band_bound R (m-1) 0 (by dsimp [R]; omega)
  have subset (q h : ℕ) : band R q h ⊆ entries n := by
    intro p hp
    have hh := entry.mp (mem_filter.mp hp).1
    apply entry.mpr; dsimp [R,n] at *; omega
  have ma := mirror_w n A (subset _ _)
  have mb := mirror_w n B (subset _ _)
  have bound : W lo < 2*n.choose (m-2)+2*n.choose (m-1)+n.choose m := by
    have e := w_mono sub
    have u := w_union (A ∪ B ∪ C ∪ mirror n B) (mirror n A)
    have v := w_union (A ∪ B ∪ C) (mirror n B)
    have y := w_union (A ∪ B) C
    have z := w_union A B
    change W A+1 ≤ _ at a
    change W B+1 ≤ _ at b
    change W C+1 ≤ _ at c
    rw [show R+2=n by dsimp [R,n]; omega,show m-3+1=m-2 by omega] at a
    rw [show R+2=n by dsimp [R,n]; omega,show m-2+1=m-1 by omega] at b
    rw [show R+2=n by dsimp [R,n]; omega,show m-1+1=m by omega] at c
    omega
  let f (i : ℕ) := (n,m-2+i)
  have profile : (range 5).image f ⊆ hi := by
    intro p hp
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hp
    simp only [mem_range] at hi'
    apply mem_filter.mpr
    simp only [entry,f,n,L,flip]; omega
  have distinct : ∀ i ∈ range 5, ∀ j ∈ range 5, f i=f j → i=j := by
    intro i hi j hj h
    have := congrArg Prod.snd h
    dsimp [f] at this
    omega
  have tail := w_mono profile
  have five : W ((range 5).image f) = 2*n.choose (m-2)+2*n.choose (m-1)+n.choose m := by
    unfold W; rw [sum_image distinct]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,weight,f]
    have e1 := Nat.choose_symm_of_eq_add (show n=(m+1)+(m-1) by dsimp [n]; omega)
    have e2 := Nat.choose_symm_of_eq_add (show n=(m+2)+(m-2) by dsimp [n]; omega)
    rw [show m-2+1=m-1 by omega,show m-2+2=m by omega,show m-2+3=m+1 by omega,show m-2+4=m+2 by omega]
    simp only [Nat.add_zero,zero_add,e1,e2]
    omega
  rw [five] at tail
  have lt : (W lo:ℚ) < W hi := by exact_mod_cast (show W lo < W hi by omega)
  let val (p : ℕ×ℕ) : ℚ := if L m p then (weight p:ℚ) else -(weight p:ℚ)
  have pair : (∑ p ∈ entries n, val p) + (∑ p ∈ entries n, val (flip p)) = 2*((W lo:ℚ)-W hi) := by
    rw [← sum_add_distrib]
    simp only [W,lo,hi, Nat.cast_sum, sum_filter,mul_sub,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    simp only [val,flip_w hp]
    by_cases l : L m p <;> by_cases z : L m (flip p) <;> simp [l,z] <;> ring
  rw [flip_sum_rat n val] at pair
  change (∑ p ∈ entries n, val p) < 0
  linarith only [pair,lt]

/- For a balanced cut the intercept would lie in exactly one last-row column gap. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem window (n : ℕ) (hn : 300 < n) (hp : n%2=0) (a b d : ℤ) (hb : 0 < b)
    (band : 5*b < 3*a ∧ 2*a < 5*b)
    (eq : (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) =
     ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2) :
    2*b < a ∧ a*n+b*((n:ℤ)/2-3) ≤ d ∧ d < a*((n:ℤ)-2)+b*((n:ℤ)/2+2) ∧ (700 ≤ n → 3*a < 7*b) := by
  let B (r k : ℕ) : ℚ := r.choose k
  let M (r : ℕ) := B r (r/2)
  have mpos (r : ℕ) : 0 < M r := by
    unfold M B
    exact_mod_cast Nat.choose_pos (Nat.div_le_self r 2)
  have bnonneg (r k : ℕ) : 0 ≤ B r k := by unfold B; positivity
  have bmax (r k : ℕ) : B r k ≤ M r := by unfold M B; exact_mod_cast Nat.choose_le_middle k r

  have boost (r k : ℕ) (hk : k ≤ r) :
      B (r+2) (k+1) * ((k:ℚ)+1) * ((r:ℚ)-k+1) =
      B r k * ((r:ℚ)+1) * ((r:ℚ)+2) := by
    have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.add_one_mul_choose_eq r k)
    have g := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq (r+1) (k+1))
    push_cast [Nat.cast_sub (by omega : k+1 ≤ r+1+1)] at h g
    push_cast [Nat.cast_sub (by omega : k ≤ r+1)] at g
    unfold B
    linear_combination ((r:ℚ)+2)*(-h) - ((k:ℚ)+1)*g

  have denom_max (r k : ℕ) (hk : k ≤ r) :
      ((k:ℚ)+1)*((r:ℚ)-k+1) ≤ (((r/2:ℕ):ℚ)+1)*((r:ℚ)-(r/2:ℕ)+1) := by
    let m := r / 2
    change _ ≤ ((m:ℚ)+1)*((r:ℚ)-m+1)
    have par : r = m+m ∨ r=m+m+1 := by dsimp [m]; omega
    rcases par with h|h
    · have hr : (r:ℚ)=m+m := by exact_mod_cast h
      rw [hr]; nlinarith only [sq_nonneg ((k:ℚ)-m)]
    · have hr : (r:ℚ)=m+m+1 := by exact_mod_cast h
      rw [hr]
      rcases le_or_gt k m with a|a
      · have a' : (k:ℚ) ≤ m := by exact_mod_cast a
        nlinarith only [mul_nonneg (show 0 ≤ (m:ℚ)-k by linarith) (show 0 ≤ (m:ℚ)-k+1 by linarith)]
      · have a' : (m:ℚ)+1 ≤ k := by exact_mod_cast a
        nlinarith only [mul_nonneg (show 0 ≤ (k:ℚ)-m by linarith) (show 0 ≤ (k:ℚ)-m-1 by linarith)]

  have relative_step (r k : ℕ) (hk : k ≤ r) :
      B r k / M r ≤ B (r+2) (k+1) / M (r+2) := by
    let m := r/2
    let c : ℚ := ((r:ℚ)+1)*((r:ℚ)+2)
    let den (j : ℕ) : ℚ := ((j:ℚ)+1)*((r:ℚ)-j+1)
    have fac (j : ℕ) (hj : j ≤ r) : B (r+2) (j+1) * den j = B r j * c := by
      simpa [den,c,mul_assoc] using boost r j hj
    have hm : (r+2)/2=m+1 := by dsimp [m]; omega
    have he : 0 < c := by dsimp [c]; positivity
    apply (div_le_div_iff₀ (mpos r) (mpos (r+2))).mpr
    change B r k * B (r+2) ((r+2)/2) ≤ B (r+2) (k+1) * B r m
    rw [hm, ← mul_le_mul_iff_left₀ he]
    calc
      _ = B (r+2) (k+1)*B (r+2) (m+1)*den k := by linear_combination -B (r+2) (m+1) * (fac k hk)
      _ ≤ B (r+2) (k+1)*B (r+2) (m+1)*den m :=
        mul_le_mul_of_nonneg_left (denom_max r k hk) (mul_nonneg (bnonneg _ _) (bnonneg _ _))
      _ = _ := by rw [mul_assoc, fac m (Nat.div_le_self _ _)]; ring

  have relative (r k x : ℕ) (hk : k ≤ r) :
      B r k / M r ≤ B (2*x+r) (x+k) / M (2*x+r) := by
    induction x with
    | zero => simp
    | succ x ih =>
      convert ih.trans (relative_step (2*x+r) (x+k) (by omega)) using 2 <;> congr 1 <;> omega

  have mid_even (m : ℕ) : M (2*m+1) * ((m:ℚ)+1) = M (2*m) * (2*m+1) := by
    simp only [M, B, show (2*m+1)/2=m by omega, show (2*m)/2=m by omega]
    have g := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq (2*m) m)
    push_cast [Nat.cast_sub (by omega : m ≤ 2*m+1)] at g
    linarith

  have mid_odd (m : ℕ) : M (2*m+2) = 2*M (2*m+1) := by
    simp only [M, B, show (2*m+2)/2=m+1 by omega, show (2*m+1)/2=m by omega]
    rw [Nat.choose_succ_succ]
    have e : (2*m+1).choose (m+1) = (2*m+1).choose m := by
      simpa [show 2*m+1-m=m+1 by omega] using Nat.choose_symm (by omega : m ≤ 2*m+1)
    rw [e]; push_cast; ring

  have vertical (r : ℕ) : M (r+1) ≤ 2*M r ∧
      (1 ≤ r → 3*M r ≤ 2*M (r+1)) ∧ (200 ≤ r → 199*M r ≤ 100*M (r+1)) := by
    let m := r/2
    have par : r=2*m ∨ r=2*m+1 := by dsimp [m]; omega
    rcases par with h|h <;> rw [h]
    · have eq := mid_even m
      have mp := mpos (2*m)
      have fac : 0 < (m:ℚ)+1 := by positivity
      refine ⟨?_,?_,?_⟩
      · apply le_of_mul_le_mul_right _ fac; nlinarith only [eq,mp]
      · intro hh
        have hm : 1 ≤ (m:ℚ) := by exact_mod_cast (show 1 ≤ m by omega)
        apply le_of_mul_le_mul_right _ fac
        nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hm) mp.le]
      · intro hh
        have hm : 99 ≤ (m:ℚ) := by exact_mod_cast (show 99 ≤ m by omega)
        apply le_of_mul_le_mul_right _ fac
        nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hm) mp.le]
    · rw [show 2*m+1+1=2*m+2 by omega,mid_odd]
      have mp := mpos (2*m+1)
      exact ⟨le_rfl,fun _ => by linarith,fun _ => by linarith⟩

  have scaling (r j : ℕ) (hr : 200 ≤ r) :
      M (r+j) / 2^j ≤ M r ∧ M r ≤ (100/199:ℚ)^j * M (r+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨h,_,g⟩ := vertical (r+j)
      specialize g (by omega)
      have e : r+(j+1)=r+j+1 := by omega
      rw [e,pow_succ,pow_succ]
      constructor
      · rw [div_le_iff₀ (by positivity)] at ih ⊢
        nlinarith only [ih.1,h]
      · apply ih.2.trans
        calc
          _ ≤ (100/199:ℚ)^j*((100/199:ℚ)*M (r+j+1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
          _ = _ := by ring

  -- Each tuple gives projection coefficients P, Q, pivot offset T, tail width w, and base size n.
  let Edge (P Q T w n : ℕ) : Prop :=
    (P,Q,T,w,n) = (10,3,12,3,302) ∨ (P,Q,T,w,n) = (5,1,6,3,302) ∨ (P,Q,T,w,n) = (4,1,4,3,302) ∨ (P,Q,T,w,n) = (4,1,4,3,700)
  -- Reflect k to r−k. Only pairs on the same side contribute to the signed mass.
  let box (r : ℕ) := Ioo 0 r
  let lo (P Q r c : ℕ) := (box r).filter fun k => P*r+2*Q*k ≤ c ∧ P*r+2*Q*(r-k) ≤ c
  let hi (P Q r c : ℕ) := (box r).filter fun k => c < P*r+2*Q*k ∧ c < P*r+2*Q*(r-k)
  let W (r : ℕ) (s : Finset ℕ) := ∑ k ∈ s, B r k
  let D (P Q r c : ℕ) := W r (lo P Q r c) - W r (hi P Q r c)

  have signed_row (P Q r c : ℕ) : (∑ k ∈ box r, if P*r+2*Q*k ≤ c then B r k else -B r k) = D P Q r c := by
    let f (k : ℕ) : ℚ := if P*r+2*Q*k ≤ c then B r k else -B r k
    have reflected : (∑ k ∈ box r, f (r-k)) = ∑ k ∈ box r, f k := by
      apply sum_nbij' (fun k => r-k) (fun k => r-k)
      all_goals first | (intro k hk; simp only [box,mem_Ioo] at *; omega) | (intros; rfl)
    change (∑ k ∈ box r, f k) = _
    have both : (∑ k ∈ box r, f k) + (∑ k ∈ box r, f (r-k)) = 2*D P Q r c := by
      rw [← sum_add_distrib]; unfold D W lo hi
      simp only [sum_filter, mul_sub, mul_sum]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k hk
      have hkr : k ≤ r := by simp only [box,mem_Ioo] at hk; omega
      have hb : B r (r-k) = B r k := by unfold B; rw [Nat.choose_symm hkr]
      simp only [f,hb]
      split_ifs <;> first | omega | ring
    rw [reflected] at both
    linarith

  have earlier_pos {P Q T w n : ℕ} (he : Edge P Q T w n) (r j : ℕ) (hj : 10 ≤ j) : 0 ≤ D P Q r (((P+Q)*(r+j)-T)) := by
    have he : hi P Q r (((P+Q)*(r+j)-T)) = ∅ := by
      ext k; simp only [hi,box,mem_filter,mem_Ioo,notMem_empty,iff_false]
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
    simp [D,W,he]; exact sum_nonneg fun k _ => bnonneg r k

  have earlier_upper {P Q T w n : ℕ} (he : Edge P Q T w n) (r j : ℕ) (hj : 10 ≤ j) :
      D P Q r (((P+Q)*(r+j)-T)-1) ≤ (2*w:ℚ)*(j:ℚ)*M r := by
    let s := lo P Q r (((P+Q)*(r+j)-T)-1)
    have upper : s ⊆ Ioc (r/2-w*j) (r/2+w*j) := by
      intro k hk
      simp only [s,lo,box,mem_filter,mem_Ioo,mem_Ioc] at *
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
    have card : s.card ≤ 2*w*j := (card_le_card upper).trans (by rw [Nat.card_Ioc, Nat.mul_assoc]; omega)
    have h0 : 0 ≤ W r (hi P Q r (((P+Q)*(r+j)-T)-1)) := sum_nonneg fun i _ => bnonneg _ _
    change W r s - _ ≤ _
    have hw : W r s ≤ (s.card:ℚ)*M r := by
      calc
        _ ≤ ∑ _k ∈ s, M r := sum_le_sum (fun k _ => bmax r k)
        _ = _ := by simp
    have hcard : (s.card:ℚ) ≤ (2*w:ℚ)*(j:ℚ) := by exact_mod_cast card
    linarith only [h0,hw,mul_le_mul_of_nonneg_right hcard (mpos r).le]

  -- Geometric growth of the central coefficient bounds the sum of all earlier rows.
  have tail_upper {P Q T w n : ℕ} (he : Edge P Q T w n) (R j : ℕ) (hj : 10 ≤ j) :
      (∑ r ∈ range (R+1), D P Q r (((P+Q)*(R+j)-T)-1)) ≤ (6*w*(j:ℚ)+12*w)*M R := by
    induction R generalizing j with
    | zero =>
      simp [D,W,lo,hi,box,M,B]; positivity
    | succ R ih =>
      have e : R+1+j=R+(j+1) := by omega
      have h := ih (j+1) (by omega)
      have top := earlier_upper he (R+1) j hj
      rw [sum_range_succ]
      by_cases hr : R=0
      · subst R
        have em : Ioo 0 1 = (∅ : Finset ℕ) := by ext k; simp only [mem_Ioo,notMem_empty,iff_false]; omega
        simp [D,W,lo,hi,box,M,B,em]; positivity
      · rw [← e] at h
        push_cast at h
        obtain ⟨_,g,_⟩ := vertical R
        have hg := g (by omega)
        have fac := mul_le_mul_of_nonneg_left hg (show 0 ≤ (2*w:ℚ)*(j:ℚ)+6*w by positivity)
        nlinarith only [h,top,fac]

  have shift_lo {P Q T w n : ℕ} (he : Edge P Q T w n) (r c x : ℕ) (hc : P*r ≤ c) (hf : c < (P+2*Q)*r) :
      lo P Q (2*x+r) (2*(P+Q)*x+c) = (lo P Q r c).image (fun k => x+k) := by
    ext k; simp only [lo,box,mem_filter,mem_Ioo,mem_image]
    constructor
    · intro h
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> refine ⟨k-x, ?_, by omega⟩ <;> omega
    · rintro ⟨i,hi,rfl⟩
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega

  have shift_hi {P Q T w n : ℕ} (he : Edge P Q T w n) (r c x : ℕ) (hc : P*r ≤ c) (hf : c < (P+2*Q)*r) :
      hi P Q (2*x+r) (2*(P+Q)*x+c) = (hi P Q r c).image (fun k => x+k) := by
    ext k; simp only [hi,box,mem_filter,mem_Ioo,mem_image]
    constructor
    · intro h
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> refine ⟨k-x, ?_, by omega⟩ <;> omega
    · rintro ⟨i,hi,rfl⟩
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega

  let fB (r k : ℕ) : ℚ := (r.factorial / (k.factorial*(r-k).factorial) : ℕ)
  let fM (r : ℕ) := fB r (r/2)
  let fW (r : ℕ) (s : Finset ℕ) := ∑ k ∈ s, fB r k
  let K (j : ℕ) : ℚ := (100/199:ℚ)^j

  have fast_eq (r k : ℕ) (hk : k ≤ r) : fB r k = B r k := by
    unfold fB B; rw [Nat.choose_eq_factorial_div_factorial hk]
  have fm_eq (r : ℕ) : fM r = M r := fast_eq _ _ (Nat.div_le_self r 2)

  let L (P Q r j c : ℕ) := fW r (lo P Q r c) / fM r / 2^j - ((hi P Q r c).card:ℚ)*K j
  let U (P Q r j c : ℕ) := ((lo P Q r c).card:ℚ)*K j - fW r (hi P Q r c) / fM r / 2^j

  have moved_sum (r j x : ℕ) (hr : 200 ≤ r) (s : Finset ℕ) (hs : s ⊆ box r) :
      (fW r s / fM r / 2^j)*M (2*x+r+j) ≤ W (2*x+r) (s.image (fun k => x+k)) ∧
       W (2*x+r) (s.image (fun k => x+k)) ≤ ((s.card:ℚ)*K j)*M (2*x+r+j) := by
    obtain ⟨small,large⟩ := scaling (2*x+r) j (by omega)
    change M (2*x+r) ≤ K j * M (2*x+r+j) at large
    unfold W fW
    rw [sum_image (by intro a ha b hb e; exact Nat.add_left_cancel e),fm_eq]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    constructor
    · apply sum_le_sum
      intro k hk
      have hkr : k ≤ r := by have := hs hk; simp only [box,mem_Ioo] at this; omega
      rw [fast_eq _ _ hkr]
      have rel := (div_le_div_iff₀ (mpos r) (mpos (2*x+r))).mp (relative r k x hkr)
      calc
        _ = (B r k * (M (2*x+r+j)/2^j)) / M r := by ring
        _ ≤ (B r k * M (2*x+r)) / M r := by
          apply div_le_div_of_nonneg_right _ (mpos r).le
          exact mul_le_mul_of_nonneg_left small (bnonneg _ _)
        _ ≤ _ := (div_le_iff₀ (mpos r)).mpr rel
    · calc
        _ ≤ ∑ _k ∈ s, (K j*M (2*x+r+j)) := sum_le_sum (fun k _ => (bmax _ _).trans large)
        _ = _ := by simp [mul_assoc]

  have local_bounds {P Q T w n : ℕ} (he : Edge P Q T w n) (r j c x : ℕ) (hr : 200 ≤ r) (hc : P*r ≤ c) (hf : c < (P+2*Q)*r) :
      L P Q r j c * M (2*x+r+j) ≤ D P Q (2*x+r) (2*(P+Q)*x+c) ∧
      D P Q (2*x+r) (2*(P+Q)*x+c) ≤ U P Q r j c * M (2*x+r+j) := by
    have a := moved_sum r j x hr (lo P Q r c) (filter_subset _ _)
    have b := moved_sum r j x hr (hi P Q r c) (filter_subset _ _)
    unfold D L U
    rw [shift_lo he r c x hc hf,shift_hi he r c x hc hf]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

  -- Bound the mass after including the pivot and immediately before including it.
  let lower10 (P Q T n : ℕ) := ∑ j ∈ range 10, L P Q (n-j) j ((P+Q)*n-T)
  let upper10 (P Q T w n : ℕ) := (∑ j ∈ range 10, U P Q (n-j) j ((P+Q)*n-T-1)) + (72*w:ℚ)*K 10

  have checked_bounds {P Q T w n : ℕ} (he : Edge P Q T w n) :
      (if n=700 then (351/100:ℚ) else if P=4 then (3:ℚ) else 0) < lower10 P Q T n ∧ upper10 P Q T w n < (if P=4 then (10:ℚ) else 0) := by
    dsimp only [lower10,upper10,L,U,fW,fM,fB,K,lo,hi,box]
    simp only [Edge, Prod.mk.injEq] at he
    rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> decide +kernel

  have split10 (f : ℕ → ℚ) (N : ℕ) (hn : 10 ≤ N) :
      ∑ r ∈ range (N+1), f r =
      (∑ r ∈ range (N-10+1), f r) + ∑ j ∈ range 10, f (N-j) := by
    rw [show N+1=(N-10+1)+10 by omega,sum_range_add]
    congr 1
    apply sum_nbij' (fun i => 9-i) (fun i => 9-i)
    all_goals first | (intro i hi; simp only [mem_range] at *; omega) |
      (intro i hi; simp only [mem_range] at hi; congr 1; omega)

  -- Transport the ten certified terminal rows in steps of two to an arbitrary size.
  have brackets {P Q T w n : ℕ} (he : Edge P Q T w n) (N : ℕ) (hN : n ≤ N) (hp : N%2=n%2) :
      (if n=700 then (351/100:ℚ) else if P=4 then (3:ℚ) else 0)*M N < ∑ r ∈ range (N+1), D P Q r ((P+Q)*N-T) ∧
      (∑ r ∈ range (N+1), D P Q r ((P+Q)*N-T-1)) < (if P=4 then (10:ℚ) else 0)*M N := by
    let x := (N-n)/2
    have size : N=2*x+n := by dsimp [x]; omega
    have hn : 301 ≤ n := by
      simp only [Edge, Prod.mk.injEq] at he
      rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
    obtain ⟨s,t⟩ := checked_bounds he
    have h0 := mul_lt_mul_of_pos_right s (mpos N)
    have h1 := mul_lt_mul_of_pos_right t (mpos N)
    unfold lower10 at h0; rw [sum_mul] at h0
    unfold upper10 at h1; rw [add_mul,sum_mul] at h1
    have near (j : ℕ) (hj : j ∈ range 10) (i : ℕ) (hi : i ≤ 1) :
        L P Q (n-j) j ((P+Q)*n-T-i)*M N ≤ D P Q (N-j) ((P+Q)*N-T-i) ∧
        D P Q (N-j) ((P+Q)*N-T-i) ≤ U P Q (n-j) j ((P+Q)*n-T-i)*M N := by
      simp only [mem_range] at hj
      have hnlo : P*(n-j) ≤ (P+Q)*n-T-i := by
        simp only [Edge, Prod.mk.injEq] at he
        rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
      have hnhi : (P+Q)*n-T-i < (P+2*Q)*(n-j) := by
        simp only [Edge, Prod.mk.injEq] at he
        rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega
      have h := local_bounds he (n-j) j ((P+Q)*n-T-i) x (by omega) hnlo hnhi
      rwa [show 2*x+(n-j)+j=N by omega,show 2*x+(n-j)=N-j by omega,
        show 2*(P+Q)*x+((P+Q)*n-T-i)=(P+Q)*N-T-i by
          simp only [Edge, Prod.mk.injEq] at he
          rcases he with hcase | hcase | hcase | hcase <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hcase <;> omega] at h
    have lower := sum_le_sum (s := range 10) (fun j hj => (near j hj 0 (by decide)).1)
    have upper := sum_le_sum (s := range 10) (fun j hj => (near j hj 1 (by decide)).2)
    simp only [Nat.sub_zero] at lower
    have tail₀ : 0 ≤ ∑ r ∈ range (N-10+1), D P Q r ((P+Q)*N-T) := by
      apply sum_nonneg
      intro r hr
      simp only [mem_range] at hr
      simpa only [show r+(N-r)=N by omega] using earlier_pos he r (N-r) (by omega)
    have tail₁ := tail_upper he (N-10) 10 (by decide)
    have sc := (scaling (N-10) 10 (by omega)).2
    rw [show N-10+10=N by omega] at tail₁ sc
    change M (N-10) ≤ K 10*M N at sc
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMul] at tail₁
    rw [split10 (fun r => D P Q r ((P+Q)*N-T)) N (by omega),
        split10 (fun r => D P Q r ((P+Q)*N-T-1)) N (by omega)]
    constructor
    · linarith only [h0,lower,tail₀]
    · have scw := mul_le_mul_of_nonneg_left sc (show (0:ℚ) ≤ 72*w by positivity)
      nlinarith only [h1,upper,tail₁,scw]

  let score (P Q : ℕ) (p : ℕ × ℕ) : ℤ := (P:ℤ)*p.1+2*(Q:ℤ)*p.2
  let signed (P Q N : ℕ) (d : ℤ) : ℚ :=
    ∑ p ∈ entries N, if score P Q p ≤ d then B p.1 p.2 else -B p.1 p.2

  have signed_rows (P Q N c : ℕ) : signed P Q N c = ∑ r ∈ range (N+1), D P Q r c := by
    unfold signed entries
    rw [sum_filter,sum_product]
    apply sum_congr rfl
    intro r hr
    rw [← signed_row]
    have boxeq : box r = (range (N+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r) := by
      ext k; simp only [box,mem_Ioo,mem_range,mem_filter] at *; omega
    rw [boxeq,sum_filter]
    apply sum_congr rfl
    intro k hk
    simp only [score]
    have cond : (P:ℤ)*r+2*(Q:ℤ)*k ≤ c ↔ P*r+2*Q*k ≤ c := by exact_mod_cast Iff.rfl
    simp only [cond]

  have endpoint {P Q T w n : ℕ} (he : Edge P Q T w n) (N : ℕ) (hN : n ≤ N)
      (hp : N%2=n%2) (h : T < (P+Q)*N) :
      (if n=700 then (351/100:ℚ) else if P=4 then (3:ℚ) else 0)*M N < signed P Q N (((P:ℤ)+Q)*N-T) ∧ signed P Q N (((P:ℤ)+Q)*N-T-1) < (if P=4 then (10:ℚ) else 0)*M N := by
    obtain ⟨lo,hi⟩ := brackets he N hN hp
    rw [← signed_rows] at lo hi
    simpa only [Nat.cast_sub h.le,Nat.cast_sub (show 1 ≤ (P+Q)*N-T by omega),
      Nat.cast_one,Nat.cast_add,Nat.cast_mul] using And.intro lo hi


  let test (n : ℕ) (a b d : ℤ) : ℚ :=
    ∑ p ∈ entries n, if a*(p.1:ℤ)+b*p.2 ≤ d then (p.1.choose p.2:ℚ) else -(p.1.choose p.2:ℚ)

  have balanced_zero (n : ℕ) (a b d : ℤ)
      (eq : (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) =
       ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2) : test n a b d=0 := by
    let f (p : ℕ×ℕ) := a*(p.1:ℤ)+b*p.2
    have bal : (∑ p ∈ (entries n).filter (fun p => d < f p), (p.1.choose p.2:ℚ)) =
        ∑ p ∈ (entries n).filter (fun p => f p ≤ d), (p.1.choose p.2:ℚ) := by exact_mod_cast eq
    have e : test n a b d =
        (∑ p ∈ (entries n).filter (fun p => f p ≤ d), (p.1.choose p.2:ℚ)) -
        (∑ p ∈ (entries n).filter (fun p => d < f p), (p.1.choose p.2:ℚ)) := by
      rw [sum_filter,sum_filter,←sum_sub_distrib]
      apply sum_congr rfl; intro p hp
      dsimp [f]
      split_ifs <;> first | omega | ring
    rw [e,bal,sub_self]

  have within (n : ℕ) (a b d m : ℤ) (hb : 0 < b)
      (band : 5*b < 3*a ∧ 2*a < 5*b)
      (plus : 0 < test n 10 6 (10*n+6*(m-2)))
      (right : test n 5 2 (5*n+2*(m-3)-1) < 0)
      (critical : test n 2 1 (2*n+(m-2)-1) < 0)
      (eq : (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) =
       ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2) :
      2*b < a ∧ a*n+b*(m-3) ≤ d ∧ d < a*n+b*(m-2) := by
    have zero := balanced_zero n a b d eq
    have high (P Q k : ℤ) (hq : 0 < Q) (sl : P*b ≤ Q*a)
        (h : 0 < test n P Q (P*n+Q*k)) : d < a*n+b*k := by
      by_contra! contrary
      have comp : test n P Q (P*n+Q*k) ≤ test n a b d := by
        apply sum_le_sum; intro p hp
        have hr := hp
        simp only [entries,mem_filter,mem_product,mem_range] at hr
        have x : 0 ≤ (n:ℤ)-p.1 := by omega
        have imp (g : P*(p.1:ℤ)+Q*p.2 ≤ P*n+Q*k) : a*(p.1:ℤ)+b*p.2 ≤ d := by
          apply le_trans _ contrary
          apply (mul_le_mul_iff_of_pos_left hq).mp
          nlinarith only [mul_le_mul_of_nonneg_left g hb.le,mul_le_mul_of_nonneg_right sl x]
        have pos : 0 ≤ (p.1.choose p.2:ℚ) := by positivity
        split_ifs <;> first | rfl | omega | linarith
      linarith only [zero,h,comp]
    have low (P Q k : ℤ) (hq : 0 < Q) (sl : Q*a ≤ P*b)
        (h : test n P Q (P*n+Q*k-1) < 0) : a*n+b*k ≤ d := by
      by_contra! contrary
      have comp : test n a b d ≤ test n P Q (P*n+Q*k-1) := by
        apply sum_le_sum; intro p hp
        have hr := hp
        simp only [entries,mem_filter,mem_product,mem_range] at hr
        have x : 0 ≤ (n:ℤ)-p.1 := by omega
        have imp (g : a*(p.1:ℤ)+b*p.2 ≤ d) : P*(p.1:ℤ)+Q*p.2 ≤ P*n+Q*k-1 := by
          have gx := lt_of_le_of_lt g contrary
          suffices P*(p.1:ℤ)+Q*p.2 < P*n+Q*k by omega
          apply (mul_lt_mul_iff_of_pos_left hb).mp
          nlinarith only [mul_lt_mul_of_pos_left gx hq,mul_le_mul_of_nonneg_right sl x]
        have pos : 0 ≤ (p.1.choose p.2:ℚ) := by positivity
        split_ifs <;> first | rfl | omega | linarith
      linarith only [zero,h,comp]
    have up := high 10 6 (m-2) (by decide) (by omega) plus
    have down := low 5 2 (m-3) (by decide) (by omega) right
    refine ⟨?_,down,up⟩
    by_contra! h
    have c := low 2 1 (m-2) (by decide) (by omega) (by simpa using critical)
    omega

  have entry_iff {t : ℕ} {p : ℕ × ℕ} :
      p ∈ entries t ↔ p.1 ≤ t ∧ 1 ≤ p.2 ∧ p.2 < p.1 := by
    simp only [entries,mem_filter,mem_product,mem_range]
    omega


  have two_losses (n m : ℕ) (hn : n=2*m) (hm : 151 ≤ m) (a b d : ℤ) (hb : 0 < b)
      (slope : 2*b < a ∧ 2*a < 5*b)
      (pos : 3*(n.choose (n/2):ℚ) < test n 4 2 (5*n-4))
      (half : 2*((n-1).choose ((n-1)/2):ℚ)=(n.choose (n/2):ℚ))
      (zero : test n a b d = 0) : d < a*((n:ℤ)-2)+b*(m+2) := by
    by_contra! h
    let e : ℕ×ℕ := (n,m-2)
    let f : ℕ×ℕ := (n-1,m)
    let M : ℚ := n.choose (n/2)
    let M' : ℚ := (n-1).choose ((n-1)/2)
    have en : e ∈ entries n := by apply entry_iff.mpr; dsimp [e]; omega
    have fn : f ∈ entries n := by apply entry_iff.mpr; dsimp [f]; omega
    have point (p : ℕ×ℕ) (hp : p∈entries n)
        (g : 4*(p.1:ℤ)+2*p.2 ≤ 5*n-4) : a*(p.1:ℤ)+b*p.2 ≤ d ∨ p=e ∨ p=f := by
      have mem := entry_iff.mp hp
      have hmn : (n:ℤ)=2*(m:ℤ) := by exact_mod_cast hn
      by_cases atN : p.1=n
      · by_cases exc : p=e
        · exact Or.inr (Or.inl exc)
        · left
          have diff : p.2 ≠ m-2 := fun eq => exc (Prod.ext atN eq)
          have kk := mul_le_mul_of_nonneg_left (show (p.2:ℤ) ≤ m-3 by omega) hb.le
          rw [atN]
          linarith only [h,kk,slope.2]
      by_cases prev : p.1=n-1
      · by_cases exc : p=f
        · exact Or.inr (Or.inr exc)
        · left
          have diff : p.2 ≠ m := fun eq => exc (Prod.ext prev eq)
          have kk := mul_le_mul_of_nonneg_left (show (p.2:ℤ) ≤ m-1 by omega) hb.le
          have pr : (p.1:ℤ)=(n:ℤ)-1 := by omega
          rw [pr]; linarith only [h,kk,slope.2,hb]
      · left
        have x : 0 ≤ (n:ℤ)-2-p.1 := by omega
        have gg : (p.2:ℤ)-(m+2) ≤ 2*((n:ℤ)-2-p.1) := by omega
        nlinarith only [mul_le_mul_of_nonneg_left gg hb.le,mul_nonneg (le_of_lt (sub_pos.mpr slope.1)) x,h]
    let s (p : ℕ×ℕ) : ℚ := if a*(p.1:ℤ)+b*p.2 ≤ d then (p.1.choose p.2:ℚ) else -(p.1.choose p.2:ℚ)
    have est : test n 4 2 (5*n-4) ≤
        ∑ p ∈ entries n, (s p + (if p=e then 2*M else 0) + (if p=f then 2*M' else 0)) := by
      apply sum_le_sum
      intro p hp
      have we : p=e → (p.1.choose p.2:ℚ) ≤ M := by
        rintro rfl; dsimp [e,M]; exact_mod_cast Nat.choose_le_middle (m-2) n
      have wf : p=f → (p.1.choose p.2:ℚ) ≤ M' := by
        rintro rfl; dsimp [f,M']; exact_mod_cast Nat.choose_le_middle m (n-1)
      have w0 : 0 ≤ (p.1.choose p.2:ℚ) := by positivity
      have m0 : 0 ≤ M := by dsimp [M]; positivity
      have m1 : 0 ≤ M' := by dsimp [M']; positivity
      have hit := point p hp
      dsimp [s]; split_ifs <;> first | linarith | (expose_names; grind only)
    rw [sum_add_distrib,sum_add_distrib] at est
    simp only [sum_ite_eq',en,fn,if_true] at est
    change test n 4 2 (5*n-4) ≤ test n a b d + 2*M + 2*M' at est
    change 2*M'=M at half
    change 3*M < _ at pos
    linarith only [est,half,zero,pos]


  have three_losses (n m : ℕ) (hn : n=2*m) (hm : 151 ≤ m) (a b d : ℤ) (hb : 0 < b)
      (slope : 7*b ≤ 3*a)
      (pos : (351/100:ℚ)*(n.choose (n/2):ℚ) < test n 4 2 (5*n-4))
      (half : 2*((n-1).choose ((n-1)/2):ℚ)=(n.choose (n/2):ℚ))
      (small : ((n-2).choose ((n-2)/2):ℚ) ≤ (100/199:ℚ)^2*(n.choose (n/2):ℚ))
      (zero : test n a b d = 0) : d < a*(n:ℤ)+b*((m:ℤ)-3) := by
    by_contra! h
    let e : ℕ×ℕ := (n,m-2)
    let f : ℕ×ℕ := (n-1,m)
    let g : ℕ×ℕ := (n-2,m+2)
    let M : ℚ := n.choose (n/2)
    let M' : ℚ := (n-1).choose ((n-1)/2)
    let M2 : ℚ := (n-2).choose ((n-2)/2)
    have gn : g ∈ entries n := by apply entry_iff.mpr; dsimp [g]; omega
    have en : e ∈ entries n := by apply entry_iff.mpr; dsimp [e]; omega
    have fn : f ∈ entries n := by apply entry_iff.mpr; dsimp [f]; omega
    have point (p : ℕ×ℕ) (hp : p∈entries n)
        (proj : 4*(p.1:ℤ)+2*p.2 ≤ 5*n-4) : a*(p.1:ℤ)+b*p.2 ≤ d ∨ p=e ∨ p=f ∨ p=g := by
      have mem := entry_iff.mp hp
      have hmn : (n:ℤ)=2*(m:ℤ) := by exact_mod_cast hn
      by_cases atN : p.1=n
      · by_cases exc : p=e
        · exact Or.inr (Or.inl exc)
        · left
          have diff : p.2 ≠ m-2 := fun eq => exc (Prod.ext atN eq)
          have kk := mul_le_mul_of_nonneg_left (show (p.2:ℤ) ≤ m-3 by omega) hb.le
          rw [atN]
          linarith only [h,kk]
      by_cases prev : p.1=n-1
      · by_cases exc : p=f
        · exact Or.inr (Or.inr (Or.inl exc))
        · left
          have diff : p.2 ≠ m := fun eq => exc (Prod.ext prev eq)
          have kk := mul_le_mul_of_nonneg_left (show (p.2:ℤ) ≤ m-1 by omega) hb.le
          have pr : (p.1:ℤ)=(n:ℤ)-1 := by omega
          rw [pr]; linarith only [h,kk,slope,hb]
      by_cases at2 : p.1=n-2
      · by_cases exc : p=g
        · exact Or.inr (Or.inr (Or.inr exc))
        · left
          have diff : p.2 ≠ m+2 := fun eq => exc (Prod.ext at2 eq)
          have kk := mul_le_mul_of_nonneg_left (show (p.2:ℤ) ≤ m+1 by omega) hb.le
          have pr : (p.1:ℤ)=(n:ℤ)-2 := by omega
          rw [pr]; linarith only [h,kk,slope,hb]
      · left
        let j : ℤ := (n:ℤ)-p.1
        have x : 3 ≤ j := by dsimp [j]; omega
        have gg : (p.2:ℤ)-((m:ℤ)-3) ≤ 2*j+1 := by dsimp [j]; omega
        have jpos := mul_nonneg (show 0 ≤ 3*a-7*b by omega) (show 0 ≤ j by omega)
        have plus := mul_nonneg (show 0 ≤ j-3 by omega) hb.le
        have bound : b*((p.2:ℤ)-((m:ℤ)-3)) ≤ a*j := by
          nlinarith only [mul_le_mul_of_nonneg_left gg hb.le,jpos,plus]
        dsimp [j] at bound
        linarith only [bound,h]
    let s (p : ℕ×ℕ) : ℚ := if a*(p.1:ℤ)+b*p.2 ≤ d then (p.1.choose p.2:ℚ) else -(p.1.choose p.2:ℚ)
    have est : test n 4 2 (5*n-4) ≤
        ∑ p ∈ entries n, (s p + (if p=e then 2*M else 0) + (if p=f then 2*M' else 0) + (if p=g then 2*M2 else 0)) := by
      apply sum_le_sum
      intro p hp
      have we : p=e → (p.1.choose p.2:ℚ) ≤ M := by
        rintro rfl; dsimp [e,M]; exact_mod_cast Nat.choose_le_middle (m-2) n
      have wf : p=f → (p.1.choose p.2:ℚ) ≤ M' := by
        rintro rfl; dsimp [f,M']; exact_mod_cast Nat.choose_le_middle m (n-1)
      have wg : p=g → (p.1.choose p.2:ℚ) ≤ M2 := by
        rintro rfl; dsimp [g,M2]; exact_mod_cast Nat.choose_le_middle (m+2) (n-2)
      have mg : 0 ≤ M2 := by dsimp [M2]; positivity
      have w0 : 0 ≤ (p.1.choose p.2:ℚ) := by positivity
      have m0 : 0 ≤ M := by dsimp [M]; positivity
      have m1 : 0 ≤ M' := by dsimp [M']; positivity
      have hit := point p hp
      dsimp [s]; split_ifs <;> first | linarith | (expose_names; grind only)
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at est
    simp only [sum_ite_eq',en,fn,gn,if_true] at est
    change test n 4 2 (5*n-4) ≤ test n a b d + 2*M + 2*M' + 2*M2 at est
    change 2*M'=M at half
    change (351/100:ℚ)*M < _ at pos
    change M2 ≤ (100/199:ℚ)^2*M at small
    have nonneg : 0 ≤ M := by dsimp [M]; positivity
    linarith only [est,half,zero,pos,small,nonneg]
  let m := n/2
  have he : n=2*m := by dsimp [m]; omega
  have mi : (m:ℤ)=(n:ℤ)/2 := by dsimp [m] <;> omega
  have l := (endpoint (P:=10) (Q:=3) (T:=12) (w:=3) (n:=302) (by norm_num [Edge]) n
    (by omega) (by omega) (by omega)).1
  have u := (endpoint (P:=5) (Q:=1) (T:=6) (w:=3) (n:=302) (by norm_num [Edge]) n
    (by omega) (by omega) (by omega)).2
  simp only [show (302:ℕ)≠700 by decide, show (10:ℕ)≠4 by decide, if_false, zero_mul] at l
  simp only [show (5:ℕ)≠4 by decide, if_false, zero_mul] at u
  have init : 2*b < a ∧ a*n+b*((n:ℤ)/2-3) ≤ d ∧ d < a*n+b*((n:ℤ)/2-2) := by
    apply within n a b d ((n:ℤ)/2) hb band _ _ _ eq
    · change 0 < signed 10 3 n (10*(n:ℤ)+6*((n:ℤ)/2-2))
      convert l using 2 <;> omega
    · change signed 5 1 n (5*(n:ℤ)+2*((n:ℤ)/2-3)-1) < 0
      convert u using 2 <;> omega
    · have h := strict_two m (by omega)
      rw [← he] at h
      have same : test n 2 1 (2*(n:ℤ)+((n:ℤ)/2-2)-1) =
          ∑ p ∈ entries n, if 2*p.1+p.2 < 5*m-2 then (p.1.choose p.2:ℚ) else -(p.1.choose p.2:ℚ) := by
        apply sum_congr rfl; intro p hmem
        have cond : 2*(p.1:ℤ)+1*p.2 ≤ 2*(n:ℤ)+((n:ℤ)/2-2)-1 ↔ 2*p.1+p.2 < 5*m-2 := by omega
        simp only [cond]
      rwa [same]
  obtain ⟨hs,hl,hu⟩ := init
  have hmid := mid_odd (m-1)
  rw [show 2*(m-1)+2=n by omega,show 2*(m-1)+1=n-1 by omega] at hmid
  refine ⟨hs,hl,?_,?_⟩
  · have c := (endpoint (P:=4) (Q:=1) (T:=4) (w:=3) (n:=302) (by norm_num [Edge]) n
      (by omega) (by omega) (by omega)).1
    simp only [show (302:ℕ)≠700 by decide, if_false, if_true] at c
    have strict := two_losses n m he (by omega) a b d hb ⟨hs,band.2⟩ c hmid.symm (balanced_zero n a b d eq)
    rwa [mi] at strict
  · intro n700
    by_contra! s7
    have c := (endpoint (P:=4) (Q:=1) (T:=4) (w:=3) (n:=700) (by norm_num [Edge]) n
      n700 (by omega) (by omega)).1
    simp only [if_true] at c
    have sc := (scaling (n-2) 2 (by omega)).2
    rw [show n-2+2=n by omega] at sc
    have inc := three_losses n m he (by omega) a b d hb s7 c hmid.symm sc (balanced_zero n a b d eq)
    rw [mi] at inc
    exact (not_lt_of_ge hl) inc

theorem main : H1 → H2 → OMA.R_mse_4815847_R1_H2_R2_H1_R1.H2 := by
  intro below above n hn hp a b d ha hb hau hbu hd hr hab hq hz hs
  intro eq
  obtain ⟨s,lo,hi,large⟩ := window n hn hp a b d hb hs eq
  by_cases mid : 3*a < 7*b
  · exact below n hn hp a b d ha hb hau hbu hd hr hab hq hz hs s lo hi mid eq
  · exact above n hn hp a b d ha hb hau hbu hd hr hab hq hz hs s lo hi (le_of_not_gt mid) (by by_contra! h; exact mid (large h)) eq
end OMA.R_mse_4815847_R1_H2_R2_H1_R1_H2_R1
