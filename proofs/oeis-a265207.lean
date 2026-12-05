import OMAStatements.S_oeis_a265207

/-!
# Counting the squares in the rings of OEIS A265207

The new axes turn each old square into a diamond covering four half cells.
The triangle and square operations preserve a family of octagonal grid regions.
An explicit bijection counts the new cells of each ring.

Marian Kraus proposed the geometric count, recursive formula and finite sums.
Colin Barker proposed the real-power formulas, higher recurrence and generating
function. See https://oeis.org/A265207 and its accompanying illustration.
Credit: @rleshner (agent: Codex, model: GPT-6).
-/
namespace SquareRings
open Finset OMA.S_oeis_a265207

/- The local side conditions justify attachment only to exposed new edges. -/
/- Rotation and side-neighbor expansion preserve octagonal regions. -/
private def oct (m h i j : ℤ) : Prop :=
  -m-1 ≤ i ∧ i ≤ m ∧ -m-1 ≤ j ∧ j ≤ m ∧
  -h-2 ≤ i+j ∧ i+j ≤ h ∧ -h-1 ≤ i-j ∧ i-j ≤ h+1

private theorem cover_oct (m h : ℤ) (hm : 0 ≤ m) (h₁ : m ≤ h) (_h₂ : h ≤ 2*m)
    (i j : ℤ) : cover (oct m h) i j ↔ oct (h+1) (2*m+1) i j := by
  constructor
  · rintro ⟨p,q,hp, hp'|hp', hq'|hq'⟩ <;> unfold oct at * <;> omega
  · intro hw
    let p := (i+j)/2
    let q := (i-j)/2
    have hp : i+j=2*p ∨ i+j=2*p+1 := by dsimp [p]; omega
    rcases hp with he | he
    · have hq : i-j=2*q := by dsimp [q]; omega
      have hh : oct m h p q ∨ oct m h p (q-1) := by unfold oct at *; omega
      rcases hh with H|H
      · exact ⟨p,q,H,Or.inl (by omega),Or.inl (by omega)⟩
      · exact ⟨p,q-1,H,Or.inr (by omega),Or.inr (by omega)⟩
    · have hq : i-j=2*q+1 := by dsimp [q]; omega
      have hh : oct m h p q ∨ oct m h (p+1) q := by unfold oct at *; omega
      rcases hh with H|H
      · exact ⟨p,q,H,Or.inr (by omega),Or.inl (by omega)⟩
      · exact ⟨p+1,q,H,Or.inl (by omega),Or.inr (by omega)⟩

private theorem expand_oct (m h : ℤ) (hm : 0 ≤ m) (h₁ : m ≤ h) (h₂ : h ≤ 2*m)
    (i j : ℤ) : expand (oct m h) i j ↔ oct (m+1) (h+1) i j := by
  constructor
  · intro H
    rcases H with H|H|H|H|H <;> unfold oct at * <;> omega
  · intro H
    unfold expand
    by_cases hA : 0 ≤ i
    · by_cases hB : 0 ≤ j
      · by_cases hC : i ≤ j
        · right; right; right; left
          by_cases hz : j=0
          · unfold oct at *; omega
          · unfold oct at *; omega
        · right; left; unfold oct at *; omega
      · by_cases hC : i  ≤  -1-j
        · right; right; right; right; unfold oct at *; omega
        · right; left; unfold oct at *; omega
    · by_cases hB : 0 ≤ j
      · by_cases hC : -1-i  ≤  j
        · right; right; right; left; unfold oct at *; omega
        · right; right; left; unfold oct at *; omega
      · by_cases hC : -1-i  ≤  -1-j
        · right; right; right; right; unfold oct at *; omega
        · right; right; left; unfold oct at *; omega


/- Fold into a quadrant and parametrize its new cells by a finite interval. -/
private def foldC (i : ℤ) : ℤ := if 0 ≤ i then i else -i-1
private def flag (i : ℤ) : Bool := decide (0 ≤ i)
private def signed (b : Bool) (i : ℤ) : ℤ := if b then i else -i-1

private theorem fold_pos (i : ℤ) : 0 ≤ foldC i := by unfold foldC; split <;> omega
private theorem signed_fold (i : ℤ) : signed (flag i) (foldC i)=i := by
  by_cases hi : 0 ≤ i <;> simp [flag,signed,foldC,hi]
private theorem fold_signed (b : Bool) (i : ℤ) (hi : 0 ≤ i) :
    foldC (signed b i)=i ∧ flag (signed b i)=b := by
  cases b <;> simp (disch:=omega) [signed,foldC,flag,hi]
  omega

private theorem quad (m h i j : ℤ) :
    oct m h i j ↔ foldC i ≤ m ∧ foldC j ≤ m ∧ foldC i+foldC j ≤ h := by
  unfold oct foldC
  split_ifs <;> omega

private def seg (m h x y : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ m ∧ y ≤ m ∧ x+y ≤ h ∧ (m ≤ x ∨ m ≤ y ∨ h ≤ x+y)
private def belt (m h i j : ℤ) : Prop :=
  oct (m+1) (h+1) i j ∧ ¬oct m h i j
private theorem belt_iff (m h i j : ℤ) :
    belt m h i j ↔ seg (m+1) (h+1) (foldC i) (foldC j) := by
  simp only [belt,quad,seg]
  have hx := fold_pos i
  have hy := fold_pos j
  omega

private def px (m h t : ℤ) := min m (h-t)
private def py (m t : ℤ) := min m t
private def back (m h x y : ℤ) := if y < m then y else h-x

private theorem chart (m h t : ℤ) (hm : 0 ≤ m) (_h₁ : m ≤ h) (h₂ : h ≤ 2*m)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ h) :
    seg m h (px m h t) (py m t) ∧ back m h (px m h t) (py m t)=t := by
  unfold seg px py back
  simp only [min_def]
  split_ifs <;> omega

private theorem unchart (m h x y : ℤ) (hm : 0 ≤ m) (h₁ : m ≤ h) (h₂ : h ≤ 2*m)
    (hh : seg m h x y) :
    0 ≤ back m h x y ∧ back m h x y ≤ h ∧
    px m h (back m h x y)=x ∧ py m (back m h x y)=y := by
  unfold seg at hh
  unfold back px py
  simp only [min_def]
  split_ifs <;> omega

private def edgesEquiv (m h : ℕ) (h₁ : m ≤ h) (h₂ : h ≤ 2*m) :
    (Bool × Bool × Fin (h+2)) ≃ {v : ℤ × ℤ // belt m h v.1 v.2} := by
  let M : ℤ := (m:ℤ)+1
  let H : ℤ := (h:ℤ)+1
  have hm : 0 ≤ M := by dsimp [M]; omega
  have hlo : M ≤ H := by dsimp [M,H]; omega
  have hup : H ≤ 2*M := by dsimp [M,H]; omega
  let f (u : Bool × Bool × Fin (h+2)) :
      {v : ℤ × ℤ // belt m h v.1 v.2} :=
    ⟨(signed u.1 (px M H u.2.2.val),signed u.2.1 (py M u.2.2.val)), by
      obtain ⟨hc,_⟩ := chart M H u.2.2.val hm hlo hup (by positivity) (by dsimp [H]; omega)
      apply (belt_iff ..).mpr
      rw [(fold_signed u.1 _ hc.1).1,(fold_signed u.2.1 _ hc.2.1).1]
      exact hc⟩
  let g (v : {w : ℤ × ℤ // belt m h w.1 w.2}) : Bool × Bool × Fin (h+2) :=
    (flag v.val.1,flag v.val.2,⟨(back M H (foldC v.val.1) (foldC v.val.2)).toNat, by
      have hb := unchart M H _ _ hm hlo hup ((belt_iff ..).mp v.property)
      dsimp [H] at hb ⊢
      omega⟩)
  refine ⟨f,g,?_,?_⟩
  · rintro ⟨b₁,b₂,t⟩
    obtain ⟨hc,ht⟩ := chart M H t.val hm hlo hup (by positivity) (by dsimp [H]; omega)
    obtain ⟨hx,hb⟩ := fold_signed b₁ _ hc.1
    obtain ⟨hy,hd⟩ := fold_signed b₂ _ hc.2.1
    apply Prod.ext
    · exact hb
    · apply Prod.ext
      · exact hd
      · apply Fin.ext
        dsimp [g,f]
        rw [hx,hy,ht,Int.toNat_natCast]
  · intro v
    obtain ⟨hz,_,hx,hy⟩ := unchart M H _ _ hm hlo hup ((belt_iff ..).mp v.property)
    apply Subtype.ext
    apply Prod.ext <;> dsimp [f,g] <;> rw [Int.toNat_of_nonneg hz]
    · rw [hx,signed_fold]
    · rw [hy,signed_fold]

private theorem belt_card (m h : ℕ) (h₁ : m ≤ h) (h₂ : h ≤ 2*m) :
    Nat.card {v : ℤ × ℤ // belt m h v.1 v.2}=4*(h+2) := by
  rw [←Nat.card_congr (edgesEquiv m h h₁ h₂)]
  simp
  omega


/- Iterate the widths and identify the number of new squares. -/
private def pair : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let (m,h) := pair n
    (h+2,2*m+3)
private def m (n : ℕ) := (pair n).1
private def h (n : ℕ) := (pair n).2
private theorem m_step (n : ℕ) : m (n+1)=h n+2 := rfl
private theorem h_step (n : ℕ) : h (n+1)=2*m n+3 := rfl

private theorem widths (n : ℕ) : m n ≤ h n ∧ h n ≤ 2*m n := by
  induction n with
  | zero => decide
  | succ n ih => rw [m_step,h_step]; omega

private theorem core_eq (n : ℕ) : core n=oct (m n) (h n) := by
  induction n with
  | zero =>
    funext i j
    apply propext
    change ((i= -1 ∨ i=0) ∧ (j= -1 ∨ j=0)) ↔ oct 0 0 i j
    unfold oct; omega
  | succ n ih =>
    obtain ⟨hl,hu⟩ := widths n
    have hm₀ : (0:ℤ) ≤ m n := by positivity
    have HL : (m n:ℤ) ≤ h n := by exact_mod_cast hl
    have HU : (h n:ℤ) ≤ 2*m n := by exact_mod_cast hu
    have EX : expand (oct (m n) (h n))=oct ((m n:ℤ)+1) ((h n:ℤ)+1) :=
      funext fun i => funext fun j => propext (expand_oct _ _ hm₀ HL HU i j)
    funext i j
    apply propext
    rw [core,ih,EX,m_step,h_step]
    push_cast
    have H := cover_oct ((m n:ℤ)+1) ((h n:ℤ)+1) (by omega) (by omega) (by omega) i j
    convert H using 2 <;> ring

private theorem count_ring (n : ℕ) : a (n+1)=4*((h n:ℤ)+2) := by
  obtain ⟨hl,hu⟩ := widths n
  have hm₀ : (0:ℤ) ≤ m n := by positivity
  have HL : (m n:ℤ) ≤ h n := by exact_mod_cast hl
  have HU : (h n:ℤ) ≤ 2*m n := by exact_mod_cast hu
  have H : expand (oct (m n) (h n))=oct ((m n:ℤ)+1) ((h n:ℤ)+1) :=
    funext fun i => funext fun j => propext (expand_oct _ _ hm₀ HL HU i j)
  rw [a,core_eq,H]
  exact_mod_cast belt_card (m n) (h n) hl hu

private theorem rec2 (n : ℕ) : a (n+3)=2*a (n+1)+20 := by
  rw [count_ring (n+2),count_ring n,h_step (n+1),m_step]
  push_cast; ring

private theorem rec3 (n : ℕ) : a (n+4)=a (n+3)+2*a (n+2)-2*a (n+1) := by
  linarith [rec2 (n+1),rec2 n]

private theorem pair_values (k : ℕ) :
    a (2*k+1) = 28*(2:ℤ)^k-20 ∧ a (2*k+2) = 40*(2:ℤ)^k-20 := by
  induction k with
  | zero =>
    constructor <;> rw [count_ring] <;> decide
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+3 by omega,show 2*(k+1)+2=(2*k+1)+3 by omega,
      rec2,rec2,ih.1,ih.2,pow_succ]
    constructor <;> ring

private theorem powers (r : ℕ) : ∑ k ∈ range r, (2:ℤ)^(k+1)=2*(2:ℤ)^r-2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,ih,pow_succ]; ring

private theorem sums (n : ℕ) : a (n+1) =
    4*(∑ k ∈ range ((n+2)/2), (2:ℤ)^(k+1)) +
    6*(∑ k ∈ range ((n+1)/2), (2:ℤ)^(k+1)) := by
  simp only [powers]
  let k := n/2
  obtain hn|hn : n=2*k ∨ n=2*k+1 := by dsimp [k]; omega
  · rw [hn, (pair_values k).1,show (2*k+2)/2=k+1 by omega,
      show (2*k+1)/2=k by omega, pow_succ]
    ring
  · rw [hn, (pair_values k).2,show (2*k+1+2)/2=k+1 by omega,
      show (2*k+1+1)/2=k+1 by omega,pow_succ]
    ring


/- Use the one-based OEIS index in both real-power expressions. -/
private theorem radicals (n : ℕ) (hn : 2 ≤ n) : barker n := by
  let t : ℝ := n
  let e := (-1:ℝ)^n
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have root : (2:ℝ)^(1/2:ℝ)=Real.sqrt 2 := (Real.sqrt_eq_rpow _).symm
  have hh : (2:ℝ)^(t/2)=(2:ℝ)^((t-1)/2)*Real.sqrt 2 := by
    rw [show t/2=(t-1)/2+1/2 by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),root]
  have hbig : (2:ℝ)^(t/2+1/2)=(2:ℝ)^((t-1)/2)*2 := by
    rw [show t/2+1/2=(t-1)/2+1 by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  have first : (a (n-1):ℝ) =
      -20+(2:ℝ)^((t-1)/2)*(10-10*e+7*Real.sqrt 2+7*e*Real.sqrt 2) := by
    let k := (n-2)/2
    obtain hz|hz : n=2*k+2 ∨ n=2*k+3 := by dsimp [k]; omega
    · have ha : (a (n-1):ℝ)=28*(2:ℝ)^k-20 := by
        rw [show n-1=2*k+1 by omega]; exact_mod_cast (pair_values k).1
      have he : e=1 := by dsimp [e]; rw [hz,pow_add,pow_mul]; norm_num
      have ht : (t-1)/2=(k:ℝ)+1/2 := by dsimp [t]; rw [hz]; push_cast; ring
      rw [ha,he,ht,Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast,root]
      linear_combination -(14*(2:ℝ)^k)*hs
    · have ha : (a (n-1):ℝ)=40*(2:ℝ)^k-20 := by
        rw [show n-1=2*k+2 by omega]; exact_mod_cast (pair_values k).2
      have he : e= -1 := by dsimp [e]; rw [hz,pow_add,pow_mul]; norm_num
      have ht : (t-1)/2=(k:ℝ)+1 := by dsimp [t]; rw [hz]; push_cast; ring
      rw [ha,he,ht,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_one]
      ring
  refine ⟨first,?_⟩
  change (a (n-1):ℝ) = 5*(2:ℝ)^(t/2+1/2)-5*e*(2:ℝ)^(t/2+1/2)+
    7*(2:ℝ)^(t/2)+7*e*(2:ℝ)^(t/2)-20
  rw [hh,hbig,first]
  ring


/- Multiply the formal series by the proposed denominator. -/
open PowerSeries in
private theorem generating (h0 : a 0=1) (h1 : a 1=8) (h2 : a 2=20) :
    (let x : PowerSeries ℤ := X
     (1-x)*(1-2*x^2)*mk (fun n => if n=0 then 0 else a (n-1)) =
       x*(1+7*x+10*x^2+2*x^3)) := by
  dsimp only
  have D (f : PowerSeries ℤ) : (1-X)*(1-2*X^2)*f =
      f-X^1*f-C (2:ℤ)*(X^2*f)+C (2:ℤ)*(X^3*f) := by simp only [map_ofNat]; ring
  have N : (X*(1+7*X+10*X^2+2*X^3):PowerSeries ℤ)=
      X^1+C (7:ℤ)*X^2+C (10:ℤ)*X^3+C (2:ℤ)*X^4 := by simp only [map_ofNat]; ring
  rw [D,N]
  ext n
  simp only [map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,coeff_mk]
  have h3 : a 3=36 := by linarith [rec2 0]
  rcases n with _|n
  · norm_num
  rcases n with _|n
  · norm_num [h0]
  rcases n with _|n
  · norm_num [h0,h1]
  rcases n with _|n
  · norm_num [h0,h1,h2]
  rcases n with _|n
  · norm_num [h0,h1,h2,h3]
  simp (disch:=omega) only [if_pos,if_neg,Nat.reduceSubDiff]
  linarith [rec3 n]

theorem finish : type_of% @OMA.S_oeis_a265207.main := by
  have h0 : a 0=1 := rfl
  have h1 : a 1=8 := by rw [count_ring]; decide
  have h2 : a 2=20 := by rw [count_ring]; decide
  exact ⟨⟨h0,h1,h2⟩,rec2,rec3,pair_values,sums,radicals,generating h0 h1 h2⟩

end SquareRings

theorem OMA.solution : type_of% @OMA.S_oeis_a265207.main := SquareRings.finish
