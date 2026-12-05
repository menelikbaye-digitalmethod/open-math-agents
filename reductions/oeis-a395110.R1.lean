import OMAStatements.S_oeis_a395110

-- uses note #468239

/-!
# The directional curvatures and the sharp peak of Alkauskas's grids

Credit: @masmt555. Giedrius Alkauskas proposed the count and its lower-bound family.
The binary-word interpolation, trace recovery, and final bijection are @wtho704's
proofs, published in wtho704/open-math-agents at commit
812cc8b8e49b838a4341239df854295509669467 (reductions/oeis-a395110.R1.lean).
The one-dimensional height bound also follows @wtho704's row-maximum argument.
The separate second-difference bound and the classification at the sharp even peak
below give the terminal-edge and nonextremal-uniqueness questions.
-/
namespace OMA.GridEnergy

/-- Discrete summation by parts with both boundary values kept explicit. -/
theorem parts (n : ℕ) (a b : ℕ → ℤ) :
    (∑ k ∈ Finset.range (n+1), (a (k+1)-a k)*(b (k+1)-b k)) =
    (∑ k ∈ Finset.range n, (2*a (k+1)-a k-a (k+2))*b (k+1)) +
      (a (n+1)-a n)*b (n+1)-(a 1-a 0)*b 0 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private theorem aligned {a b h k : ℤ}
    (ha : |h-2*a| ≤ 1) (hb : |k-2*b| ≤ 1) : 0 ≤ (a-b)*(h-k) := by
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  rcases lt_trichotomy a b with low|eq|high
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · simp [eq]
  · exact mul_nonneg (by omega) (by omega)

/-- Each of the two integer currents has a common potential within a half-unit.
Divergence zero forces its drop to vanish on every edge with nonzero current. -/
theorem zero_energy {n : ℕ} (u w h : ℕ → ℕ → ℤ)
    (bounds : ∀ x y, x ≤ n+1 → y ≤ n+1 →
      x=0 ∨ x=n+1 ∨ y=0 ∨ y=n+1 → h x y=1)
    (au : ∀ x y, 1 ≤ x → x ≤ n → y ≤ n+1 → |h x y-2*u x y| ≤ 1)
    (aw : ∀ x y, 1 ≤ y → y ≤ n → x ≤ n+1 → |h x y-2*w x y| ≤ 1)
    (div : ∀ x y, x < n → y < n →
      (2*u (x+1) (y+1)-u (x+1) y-u (x+1) (y+2)) +
      (2*w (x+1) (y+1)-w x (y+1)-w (x+2) (y+1)) = 0) :
    (∀ x y, x < n → y ≤ n →
      (u (x+1) (y+1)-u (x+1) y)*(h (x+1) (y+1)-h (x+1) y)=0) ∧
    (∀ x y, y < n → x ≤ n →
      (w (x+1) (y+1)-w x (y+1))*(h (x+1) (y+1)-h x (y+1))=0) := by
  classical
  let A := fun x y => (u (x+1) (y+1)-u (x+1) y)*(h (x+1) (y+1)-h (x+1) y)
  let B := fun x y => (w (x+1) (y+1)-w x (y+1))*(h (x+1) (y+1)-h x (y+1))
  let X := fun x y => (2*u (x+1) (y+1)-u (x+1) y-u (x+1) (y+2))*(h (x+1) (y+1)-1)
  let Y := fun x y => (2*w (x+1) (y+1)-w x (y+1)-w (x+2) (y+1))*(h (x+1) (y+1)-1)
  have sa (x : ℕ) (hx : x<n) : (∑ y ∈ Finset.range (n+1), A x y) = ∑ y ∈ Finset.range n, X x y := by
    have p := parts n (u (x+1)) (fun y => h (x+1) y - 1)
    simpa [A,X,bounds (x+1) 0 (by omega) (by omega) (by tauto),
      bounds (x+1) (n+1) (by omega) le_rfl (by tauto)] using p
  have sb (y : ℕ) (hy : y<n) : (∑ x ∈ Finset.range (n+1), B x y) = ∑ x ∈ Finset.range n, Y x y := by
    have p := parts n (fun x => w x (y+1)) (fun x => h x (y+1)-1)
    simpa [B,Y,bounds 0 (y+1) (by omega) (by omega) (by tauto),
      bounds (n+1) (y+1) le_rfl (by omega) (by tauto)] using p
  have allzero : (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n+1), A x y) +
      (∑ y ∈ Finset.range n, ∑ x ∈ Finset.range (n+1), B x y) = 0 := by
    calc
      _ = (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, X x y) +
          (∑ y ∈ Finset.range n, ∑ x ∈ Finset.range n, Y x y) :=
        congrArg₂ (·+·) (Finset.sum_congr rfl (fun x hx => sa x (Finset.mem_range.mp hx)))
          (Finset.sum_congr rfl (fun y hy => sb y (Finset.mem_range.mp hy)))
      _ = (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, (X x y+Y x y)) := by
        rw [Finset.sum_comm (s:=Finset.range n) (t:=Finset.range n) (f:=fun y x => Y x y)]
        simp [Finset.sum_add_distrib]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        dsimp [X,Y]
        rw [←add_mul,div x y (Finset.mem_range.mp hx) (Finset.mem_range.mp hy),zero_mul]
  have ga (x y : ℕ) (hx : x<n) (hy : y≤n) : 0 ≤ A x y :=
    aligned (au (x+1) (y+1) (by omega) (by omega) (by omega))
      (au (x+1) y (by omega) (by omega) (by omega))
  have gb (y x : ℕ) (hy : y<n) (hx : x≤n) : 0 ≤ B x y :=
    aligned (aw (x+1) (y+1) (by omega) (by omega) (by omega))
      (aw x (y+1) (by omega) (by omega) (by omega))
  have posSum (V : ℕ → ℕ → ℤ) (hv : ∀ x y, x<n → y≤n → 0 ≤ V x y) :
      0 ≤ ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n+1), V x y :=
    Finset.sum_nonneg (fun x hx => Finset.sum_nonneg (fun y hy =>
      hv x y (Finset.mem_range.mp hx) (by simpa using hy)))
  have isolate (V : ℕ → ℕ → ℤ) (hv : ∀ x y, x<n → y≤n → 0 ≤ V x y)
      (hz : (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n+1), V x y)=0)
      (x y : ℕ) (hx : x<n) (hy : y≤n) : V x y=0 := by
    have row := (Finset.sum_eq_zero_iff_of_nonneg (fun x hx =>
      Finset.sum_nonneg (fun y hy => hv x y (Finset.mem_range.mp hx) (by simpa using hy)))).mp hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy' => hv x y hx (by simpa using hy'))).mp
      (row x (Finset.mem_range.mpr hx)) y (Finset.mem_range.mpr (by omega))
  have p := posSum A ga
  have q := posSum (fun y x => B x y) gb
  exact ⟨isolate A ga (by omega),fun x y hy hx => isolate (fun y x => B x y) gb (by omega) y x hy hx⟩

end OMA.GridEnergy
namespace OMA.GridEnergy

private theorem extend_edge {v v₀ h h₀ : ℤ} (b₀ : 0 ≤ v₀ ∧ v₀ ≤ 1)
    (hp : 0 ≤ h₀ ∧ h₀ ≤ 2) (link : |h-2*v| ≤ 1) (z : (v-v₀)*(h-h₀)=0) :
    0 ≤ v ∧ v ≤ 1 := by
  rcases mul_eq_zero.mp z with q|q <;> have t := abs_le.mp link <;> omega

/-- For gradient fields on a finite square, bounding the full integer Laplacian
between zero and two bounds each axial second difference between zero and one.
The same proof works with distinct side lengths. -/
theorem axial_binary {n : ℕ} {f : ℕ → ℕ → ℤ}
    (bd : ∀ x y, x ≤ n+1 → y ≤ n+1 → x=0 ∨ x=n+1 ∨ y=0 ∨ y=n+1 → f x y=0)
    (lap : ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
      0 ≤ 4*f x y-f (x-1) y-f (x+1) y-f x (y-1)-f x (y+1) ∧
      4*f x y-f (x-1) y-f (x+1) y-f x (y-1)-f x (y+1) ≤ 2) :
    ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
    (0 ≤ 2*f x y-f (x-1) y-f (x+1) y ∧ 2*f x y-f (x-1) y-f (x+1) y ≤ 1) ∧
    (0 ≤ 2*f x y-f x (y-1)-f x (y+1) ∧ 2*f x y-f x (y-1)-f x (y+1) ≤ 1) := by
  let U := fun x y => 2*f x y - f (x-1) y - f (x+1) y
  let W := fun x y => 1-(2*f x y - f x (y-1) - f x (y+1))
  let H := fun x y => if x=0 ∨ x=n+1 ∨ y=0 ∨ y=n+1 then 1 else U x y + W x y
  have bh (x y : ℕ) (b : x=0 ∨ x=n+1 ∨ y=0 ∨ y=n+1) : H x y=1 := if_pos b
  have hi (x y : ℕ) (x₀ : 1 ≤ x) (xn : x ≤ n) (y₀ : 1 ≤ y) (yn : y ≤ n) :
      H x y=U x y+W x y := if_neg (by omega)
  have bu (x y : ℕ) (x₀ : 1 ≤ x) (xn : x ≤ n) (b : y=0 ∨ y=n+1) : U x y=0 := by
    dsimp [U]
    rw [bd x y (by omega) (by omega) (by tauto), bd (x-1) y (by omega) (by omega) (by tauto),
      bd (x+1) y (by omega) (by omega) (by tauto)]; norm_num
  have bw (x y : ℕ) (y₀ : 1 ≤ y) (yn : y ≤ n) (b : x=0 ∨ x=n+1) : W x y=1 := by
    dsimp [W]
    rw [bd x y (by omega) (by omega) (by tauto), bd x (y-1) (by omega) (by omega) (by tauto),
      bd x (y+1) (by omega) (by omega) (by tauto)]; norm_num
  have ua (x y : ℕ) (x₀ : 1 ≤ x) (xn : x ≤ n) (yn : y ≤ n+1) : |H x y-2*U x y| ≤ 1 := by
    by_cases b : y=0 ∨ y=n+1
    · rw [bu x y x₀ xn b,bh x y (by tauto)]; norm_num
    · rw [hi x y x₀ xn (by omega) (by omega)]
      have p := lap x y x₀ xn (by omega) (by omega)
      dsimp [U,W]
      exact abs_le.mpr (by omega)
  have wa (x y : ℕ) (y₀ : 1 ≤ y) (yn : y ≤ n) (xn : x ≤ n+1) : |H x y-2*W x y| ≤ 1 := by
    by_cases b : x=0 ∨ x=n+1
    · rw [bw x y y₀ yn b,bh x y (by tauto)]; norm_num
    · rw [hi x y (by omega) (by omega) y₀ yn]
      have p := lap x y (by omega) (by omega) y₀ yn
      dsimp [U,W]
      exact abs_le.mpr (by omega)
  obtain ⟨zu,zw⟩ := zero_energy U W H (fun x y _ _ => bh x y) ua wa (by
    intro x y _ _
    dsimp [U,W]
    ring)
  have cells (k : ℕ) (x y : ℕ) (hk : x+y ≤ k) (xn : x<n) (yn : y<n) :
      (0 ≤ U (x+1) (y+1) ∧ U (x+1) (y+1) ≤ 1) ∧
      (0 ≤ W (x+1) (y+1) ∧ W (x+1) (y+1) ≤ 1) := by
    induction k using Nat.strong_induction_on generalizing x y with
    | h k ih =>
      have prevu : (0 ≤ U (x+1) y ∧ U (x+1) y ≤ 1) ∧ (0 ≤ H (x+1) y ∧ H (x+1) y ≤ 2) := by
        cases y with
        | zero => rw [bu (x+1) 0 (by omega) (by omega) (by tauto), bh (x+1) 0 (by tauto)]; decide
        | succ t =>
          have v := ih (x+t) (by omega) x t (by omega) xn (by omega)
          rw [hi (x+1) (t+1) (by omega) (by omega) (by omega) (by omega)]
          omega
      have prevw : (0 ≤ W x (y+1) ∧ W x (y+1) ≤ 1) ∧ (0 ≤ H x (y+1) ∧ H x (y+1) ≤ 2) := by
        cases x with
        | zero => rw [bw 0 (y+1) (by omega) (by omega) (by tauto), bh 0 (y+1) (by tauto)]; decide
        | succ t =>
          have v := ih (t+y) (by omega) t y (by omega) (by omega) yn
          rw [hi (t+1) (y+1) (by omega) (by omega) (by omega) (by omega)]
          omega
      exact ⟨extend_edge prevu.1 prevu.2 (ua _ _ (by omega) (by omega) (by omega)) (zu x y xn (by omega)),
        extend_edge prevw.1 prevw.2 (wa _ _ (by omega) (by omega) (by omega)) (zw x y yn (by omega))⟩
  intro x y x₀ xn y₀ yn
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y≠0)
  have h := cells (x+y) x y (by omega) (by omega) (by omega)
  dsimp [U,W] at h
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  omega

end OMA.GridEnergy

namespace OMA.GridTriangle

/-- The weak maximum principle on a lattice triangle, with strict boundary values
on its horizontal side. Equality propagates vertically to that side. -/
theorem strict_triangle {N : ℕ} {u : ℕ → ℕ → ℤ}
    (hboundary : ∀ x y, x ≤ y → y ≤ N → x = 0 ∨ x = y ∨ y = N → 0 ≤ u x y)
    (htop : ∀ x, 0 < x → x < N → 0 < u x N)
    (hlap : ∀ x y, 0 < x → x < y → y < N →
      u (x-1) y + u (x+1) y + u x (y-1) + u x (y+1) ≤ 4*u x y)
    {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < N) : 0 < u i j := by
  classical
  let D := ((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter
    (fun p : ℕ × ℕ => p.1 ≤ p.2)
  have memD (x y : ℕ) : (x,y) ∈ D ↔ x ≤ y ∧ y ≤ N := by
    simp [D]
    omega
  have nD : D.Nonempty := ⟨(0,0), (memD _ _).2 (by omega)⟩
  obtain ⟨p, hp, hm⟩ := D.exists_min_image (fun a => u a.1 a.2) nD
  let c := u p.1 p.2
  have lower (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ N) : c ≤ u x y :=
    hm (x,y) ((memD x y).2 ⟨hxy,hy⟩)
  have next {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y < N)
      (he : u x y = c) : u x (y+1) = c := by
    have l₁ := lower (x-1) y (by omega) (by omega)
    have l₂ := lower (x+1) y (by omega) (by omega)
    have l₃ := lower x (y-1) (by omega) (by omega)
    have l₄ := lower x (y+1) (by omega) (by omega)
    have hl := hlap x y hx hxy hy
    omega
  have top_of_eq {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ N)
      (he : u x y = c) : u x N = c := by
    have step (k : ℕ) (hk : y+k ≤ N) : u x (y+k) = c := by
      induction k with
      | zero => simpa using he
      | succ k ih => exact next (y:=y+k) hx (by omega) (by omega) (ih (by omega))
    simpa [Nat.add_sub_of_le hy] using step (N-y) (by omega)
  have cn : 0 ≤ c := by
    obtain ⟨x,y⟩ := p
    obtain ⟨hxy,hy⟩ := (memD x y).1 hp
    by_cases b : x = 0 ∨ x = y ∨ y = N
    · exact hboundary x y hxy hy b
    · have he := top_of_eq (x:=x) (y:=y) (by omega) (by omega) hy rfl
      have ht := htop x (by omega) (by omega)
      omega
  have l := lower i j (by omega) (by omega)
  by_contra hn
  have he := top_of_eq hi hij (by omega) (by omega)
  have ht := htop i hi (by omega)
  omega

end OMA.GridTriangle

namespace OMA.GridTriangle

/-- On an m by m quadrant use coordinates x=i and y=m-j so reflection in
the diagonal exchanges scalars. If the Laplacian defect is nonnegative on the
upper triangle and nonpositive on its reflection, a pinned row determines
the entire zero-boundary field. -/
theorem triangular_rigidity {m : ℕ} (hm : 3 ≤ m) {w : ℕ → ℕ → ℤ}
    (bound : ∀ x y, x ≤ m → y ≤ m →
      x = 0 ∨ x = m ∨ y = 0 ∨ y = m → w x y = 0)
    (pin : ∀ x, x ≤ m → w x 1 = 0)
    (pos : ∀ x y, 0 < x → x ≤ y → y < m →
      0 ≤ 4*w x y - w (x-1) y - w (x+1) y - w x (y-1) - w x (y+1))
    (neg : ∀ x y, 0 < y → y < x → x < m →
      4*w x y - w (x-1) y - w (x+1) y - w x (y-1) - w x (y+1) ≤ 0) :
    ∀ x y, x ≤ m → y ≤ m → w x y = 0 := by
  let H := fun x y => w x y - w y x
  have hbd (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ m)
      (hb : x=0 ∨ x=y ∨ y=m) : H x y = 0 := by
    dsimp [H]
    rcases hb with h|h|h
    · rw [bound x y (by omega) hy (by tauto), bound y x hy (by omega) (by tauto), sub_self]
    · simp [h]
    · rw [bound x y (by omega) hy (by tauto), bound y x hy (by omega) (by tauto), sub_self]
  have hsup (x y : ℕ) (hx : 0 < x) (hxy : x < y) (hy : y < m) :
      H (x-1) y + H (x+1) y + H x (y-1) + H x (y+1) ≤ 4 * H x y := by
    dsimp [H]
    linarith [pos x y hx hxy.le hy, neg y x hx hxy hy]
  have nonneg (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ m) : 0 ≤ H x y := by
    by_cases h : x=0 ∨ x=y ∨ y=m
    · rw [hbd x y hxy hy h]
    · have a := strict_triangle (u:=fun i j => H i j+1)
          (fun i j hij hj hb => by rw [hbd i j hij hj hb]; decide)
          (fun i hi him => by rw [hbd i m him.le le_rfl (by tauto)]; decide)
          (fun i j hi hij hj => by linarith [hsup i j hi hij hj])
          (i:=x) (j:=y) (by omega) (by omega) (by omega)
      omega
  have tip : H 1 2 = 0 := by
    have a := pos 1 1 (by decide) le_rfl (by omega)
    norm_num at a
    rw [pin 1 (by omega), pin 2 (by omega), pin 0 (by omega),
      bound 1 0 (by omega) (by omega) (by tauto)] at a
    have b := nonneg 1 2 (by decide) (by omega)
    dsimp [H] at b ⊢
    rw [pin 2 (by omega)] at b ⊢
    omega
  have neighbors (x y : ℕ) (hx : 0<x) (hxy : x < y) (hy : y < m) (he : H x y = 0) :
      H (x+1) y = 0 ∧ H x (y+1) = 0 := by
    have a := hsup x y hx hxy hy
    have n₁ := nonneg (x-1) y (by omega) (by omega)
    have n₂ := nonneg (x+1) y (by omega) (by omega)
    have n₃ := nonneg x (y-1) (by omega) (by omega)
    have n₄ := nonneg x (y+1) (by omega) (by omega)
    omega
  have row (y : ℕ) (hy : 2+y ≤ m) : H 1 (2+y) = 0 := by
    induction y with
    | zero => exact tip
    | succ k ih =>
      exact (neighbors 1 (2+k) (by decide) (by omega) (by omega) (ih (by omega))).2
  have eqh (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ m) : H x y = 0 := by
    by_cases b : x=0 ∨ x=y ∨ y=m
    · exact hbd x y hxy hy b
    · have allx (k : ℕ) (hk : 1+k ≤ x) : H (1+k) y = 0 := by
        induction k with
        | zero =>
          simpa [show 2+(y-2)=y by omega] using row (y-2) (by omega)
        | succ k ih =>
          exact (neighbors (1+k) y (by omega) (by omega) (by omega) (ih (by omega))).1
      simpa [show 1+(x-1)=x by omega] using allx (x-1) (by omega)
  have reflect (x y : ℕ) (hx : x ≤ m) (hy : y ≤ m) : w x y = w y x := by
    rcases le_total x y with h|h
    · exact sub_eq_zero.mp (eqh x y h hy)
    · exact (sub_eq_zero.mp (eqh y x h hx)).symm
  have harmonic (x y : ℕ) (hx : 0<x) (hxy : x < y) (hy : y < m) :
      4*w x y - w (x-1) y - w (x+1) y - w x (y-1) - w x (y+1) = 0 := by
    have a := neg y x hx hxy hy
    rw [reflect y x (by omega) (by omega), reflect (y-1) x (by omega) (by omega),
      reflect (y+1) x (by omega) (by omega), reflect y (x-1) (by omega) (by omega),
      reflect y (x+1) (by omega) (by omega)] at a
    linarith [pos x y hx hxy.le hy]
  have zero_upper (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ m) : w x y = 0 := by
    induction x using Nat.strong_induction_on generalizing y with
    | h x ih =>
      by_cases b : x=0 ∨ y=m
      · exact bound x y (by omega) hy (by tauto)
      by_cases one : x=1
      · subst x
        rw [reflect 1 y (by omega) hy, pin y hy]
      have h := harmonic (x-1) y (by omega) (by omega) (by omega)
      rw [show x-1+1=x by omega, ih (x-1) (by omega) y (by omega) hy,
        ih (x-1-1) (by omega) y (by omega) hy,
        ih (x-1) (by omega) (y-1) (by omega) (by omega),
        ih (x-1) (by omega) (y+1) (by omega) (by omega)] at h
      omega
  intro x y hx hy
  rcases le_total x y with h|h
  · exact zero_upper x y h hy
  · rw [reflect x y hx hy]
    exact zero_upper y x h hx

end OMA.GridTriangle

namespace OMA.GridTriangle

/-- The double of the maximal folded quadratic profile in reflected coordinates.
The second difference is zero on one closed triangle and four on the other. -/
theorem profile_laplacian {m : ℕ} {G : ℕ → ℕ → ℤ}
    (hG : ∀ x y, G x y = 2*(x:ℤ)*((m:ℤ)-y) -
      max 0 ((x:ℤ)-y) * (max 0 ((x:ℤ)-y)-1))
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    4*G x y - G (x-1) y - G (x+1) y - G x (y-1) - G x (y+1) =
      if x ≤ y then 0 else 4 := by
  simp only [hG, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_sub (by omega : 1 ≤ y),
    Nat.cast_add, Nat.cast_one]
  split_ifs with hxy
  · rcases hxy.eq_or_lt with e|l
    · subst y
      simp only [sub_self, max_self]
      rw [max_eq_left (by omega : (x:ℤ)-1-x ≤ 0),
        max_eq_right (by omega : 0 ≤ (x:ℤ)+1-x),
        max_eq_right (by omega : 0 ≤ (x:ℤ)-(x-1)),
        max_eq_left (by omega : (x:ℤ)-(x+1) ≤ 0)]
      ring
    · rw [max_eq_left (by omega : (x:ℤ)-y ≤ 0),
        max_eq_left (by omega : (x:ℤ)-1-y ≤ 0),
        max_eq_left (by omega : (x:ℤ)+1-y ≤ 0),
        max_eq_left (by omega : (x:ℤ)-(y-1) ≤ 0),
        max_eq_left (by omega : (x:ℤ)-(y+1) ≤ 0)]
      ring
  · rw [max_eq_right (by omega : 0 ≤ (x:ℤ)-y),
      max_eq_right (by omega : 0 ≤ (x:ℤ)-1-y),
      max_eq_right (by omega : 0 ≤ (x:ℤ)+1-y),
      max_eq_right (by omega : 0 ≤ (x:ℤ)-(y-1)),
      max_eq_right (by omega : 0 ≤ (x:ℤ)-(y+1))]
    ring

/-- A quadrant whose two central traces and one adjacent trace agree with the
explicit extremal profile is determined without any axial-curvature assumption. -/
theorem extremal_quadrant {m : ℕ} (hm : 3 ≤ m) {f G : ℕ → ℕ → ℤ}
    (hG : ∀ x y, G x y = 2*(x:ℤ)*((m:ℤ)-y) -
      max 0 ((x:ℤ)-y) * (max 0 ((x:ℤ)-y)-1))
    (hbd : ∀ x y, x ≤ m → y ≤ m → x=0 ∨ x=m ∨ y=0 ∨ y=m → 2*f x y = G x y)
    (hp : ∀ x, x ≤ m → 2*f x 1 = G x 1)
    (hΔ : ∀ x y, 0<x → x < m → 0<y → y < m →
      0 ≤ 4*f x y-f (x-1) y-f (x+1) y-f x (y-1)-f x (y+1) ∧
      4*f x y-f (x-1) y-f (x+1) y-f x (y-1)-f x (y+1) ≤ 2) :
    ∀ x y, x ≤ m → y ≤ m → 2*f x y = G x y := by
  let w := fun x y => 2*f x y-G x y
  have allz := triangular_rigidity (w:=w) hm
    (fun x y hx hy hb => sub_eq_zero.mpr (hbd x y hx hy hb))
    (fun x hx => sub_eq_zero.mpr (hp x hx)) (by
      intro x y hx hxy hy
      have a := profile_laplacian hG hx (by omega : 0 < y)
      rw [if_pos hxy] at a
      dsimp [w]
      linarith [(hΔ x y hx (by omega) (by omega) hy).1]) (by
      intro x y hy hxy hx
      have a := profile_laplacian hG (by omega : 0 < x) hy
      rw [if_neg (by omega : ¬x ≤ y)] at a
      dsimp [w]
      linarith [(hΔ x y (by omega) hx hy (by omega)).2])
  exact fun x y hx hy => sub_eq_zero.mp (allz x y hx hy)

end OMA.GridTriangle


namespace OMA.GridTriangle

theorem even_envelope (m : ℕ) :
    ∃ B : ℕ → ℤ, B 0=0 ∧ B (2*m+1)=0 ∧
      (∀ i, 0 < i → i < 2*m+1 → 2*B i - B (i-1) - B (i+1) = 1) ∧
      (∀ i, 2*B i=(i:ℤ)*(2*m+1-i)) ∧
      (∀ i, B m ≤ B i → i=m ∨ i=m+1) := by
  let B := fun i : ℕ => (m:ℤ)*i-i.choose 2
  have step (i : ℕ) : B (i+1) = B i + m - i := by
    simp only [B, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    ring
  have doubled (i : ℕ) : 2 * B i = (i:ℤ)*(2*m+1-i) := by
    induction i with
    | zero => simp [B]
    | succ i ih =>
      rw [step]
      push_cast
      linarith
  refine ⟨B, by simp [B], ?_, ?_, doubled, ?_⟩
  · have a := doubled (2*m+1)
    push_cast at a
    linarith
  · intro i hi _
    have a := step (i-1)
    rw [show i-1+1=i by omega] at a
    rw [Nat.cast_sub (by omega : 1 ≤ i)] at a
    rw [step]
    norm_num at a
    linarith
  · intro i h
    have eq : 2*B m-2*B i = ((i:ℤ)-m)*((i:ℤ)-m-1) := by rw [doubled,doubled]; ring
    by_contra! ne
    rcases lt_or_ge i m with H|H
    · have h₁ : (i:ℤ)-m < 0 := by omega
      have h₂ : (i:ℤ)-m-1 < 0 := by omega
      have := mul_pos_of_neg_of_neg h₁ h₂
      omega
    · have h₁ : 0 < (i:ℤ)-m := by omega
      have h₂ : 0 < (i:ℤ)-m-1 := by omega
      have := mul_pos h₁ h₂
      omega

/-- The one-dimensional concave roof with zero endpoints is strictly positive
in the interior unless it vanishes everywhere. -/
theorem roof_alternative {N : ℕ} {d : ℕ → ℤ} (h₀ : d 0 = 0) (hN : d N = 0)
    (hc : ∀ i, 0 < i → i < N → d (i-1)+d (i+1) ≤ 2*d i) :
    (∀ i, i ≤ N → 0 ≤ d i) ∧
      (∀ i, 0 < i → i < N → d i=0 → ∀ x, x ≤ N → d x=0) := by
  obtain ⟨k,hk,hmin⟩ := (Finset.range (N+1)).exists_min_image d ⟨0, by simp⟩
  have hkN : k ≤ N := by simpa using hk
  have low (j : ℕ) (hj : j ≤ N) : d k ≤ d j := hmin j (Finset.mem_range.mpr (by omega))
  have next {j : ℕ} {c : ℤ} (j₀ : 0 < j) (jN : j < N) (ej : d j=c)
      (l : ∀ t, t ≤ N → c ≤ d t) : d (j-1)=c ∧ d (j+1)=c := by
    have h₁ := l (j-1) (by omega)
    have h₂ := l (j+1) (by omega)
    have h₃ := hc j j₀ jN
    omega
  have right {i : ℕ} {c : ℤ} (hi : 0 < i) (he : d i=c) (l : ∀ t, t ≤ N → c ≤ d t)
      (r : ℕ) (hr : i+r ≤ N) : d (i+r) = c := by
    induction r with
    | zero => simpa using he
    | succ r ih => exact (next (j:=i+r) (by omega) (by omega) (ih (by omega)) l).2
  have nz (j : ℕ) (hj : j ≤ N) : 0 ≤ d j := by
    have lj := low j hj
    by_contra! n
    have ki : 0 < k := by
      by_contra! e
      have ek : k=0 := by omega
      rw [ek,h₀] at lj
      omega
    have endval := right (i:=k) ki rfl low (N-k) (by omega)
    rw [show k+(N-k)=N by omega] at endval
    omega
  refine ⟨nz, ?_⟩
  intro i hi hiN he x hx
  rcases le_total i x with h|h
  · simpa [show i+(x-i)=x by omega] using right hi he nz (x-i) (by omega)
  · have left (r : ℕ) (hr : r ≤ i) : d (i-r)=0 := by
      induction r with
      | zero => simpa using he
      | succ r ih =>
        have a := (next (j:=i-r) (by omega) (by omega) (ih (by omega)) nz).1
        simpa [Nat.sub_sub] using a
    simpa [show i-(i-x)=x by omega] using left (i-x) (by omega)

theorem row_maxima {N : ℕ} (f : ℕ → ℕ → ℤ)
    (hb : ∀ x y, x ≤ N → y ≤ N → x=0 ∨ x=N ∨ y=0 ∨ y=N → f x y=0)
    (hl : ∀ x y, 0 < x → x < N → 0 < y → y < N →
      4*f x y-f (x-1) y-f (x+1) y-f x (y-1)-f x (y+1) ≤ 2) :
    ∃ M : ℕ → ℤ, M 0=0 ∧ M N=0 ∧
      (∀ x, x ≤ N → (∀ y, y ≤ N → f x y ≤ M x) ∧ ∃ y ≤ N, f x y=M x) ∧
      ∀ x, 0 < x → x < N → 2*M x-M (x-1)-M (x+1) ≤ 1 := by
  classical
  have pick (i : ℕ) : ∃ j ≤ N, ∀ k, k ≤ N → f i k ≤ f i j := by
    obtain ⟨j,hj,h⟩ := (Finset.range (N+1)).exists_max_image (f i) ⟨0,by simp⟩
    exact ⟨j,by simpa using hj, fun k hk => h k (Finset.mem_range.mpr (by omega))⟩
  choose k innen maxk using pick
  let M := fun x => f x (k x)
  have leM (x y : ℕ) (hy : y ≤ N) : f x y ≤ M x := maxk x y hy
  have nonneg (x : ℕ) (hx : x ≤ N) : 0 ≤ M x := by
    have a := leM x 0 (by omega)
    rw [hb x 0 hx (by omega) (by tauto)] at a
    exact a
  refine ⟨M,hb 0 (k 0) (by omega) (innen 0) (by tauto),
    hb N (k N) le_rfl (innen N) (by tauto),
    fun x _ => ⟨leM x, k x, innen x,rfl⟩, ?_⟩
  intro x hx hxN
  by_cases pos : 0 < M x
  · have ex : ∃ j, j ≤ N ∧ f x j = M x := ⟨k x, innen x,rfl⟩
    let j := Nat.find ex
    have spec : j ≤ N ∧ f x j=M x := Nat.find_spec ex
    have j₀ : 0 < j := by
      by_contra! h
      have ej : j=0 := by omega
      rw [ej, hb x 0 (by omega) (by omega) (by tauto)] at spec
      omega
    have jN : j < N := by
      by_contra! h
      have ej : j=N := by omega
      rw [ej, hb x N (by omega) (by omega) (by tauto)] at spec
      omega
    have preval := leM x (j-1) (by omega)
    have notprev : ¬ (j-1 ≤ N ∧ f x (j-1)=M x) := Nat.find_min ex (m:=j-1) (by omega : j-1 < j)
    have h₁ := leM (x-1) j (by omega)
    have h₂ := leM (x+1) j (by omega)
    have h₃ := leM x (j+1) (by omega)
    have h₄ := hl x j hx hxN j₀ jN
    omega
  · have h₁ := nonneg (x-1) (by omega)
    have h₂ := nonneg (x+1) (by omega)
    omega

end OMA.GridTriangle

namespace OMA.GridTriangle

/-- On touching the global ceiling anywhere, every row must reach the
one-dimensional ceiling for that row. -/
theorem row_contact {m : ℕ} (hm : 0 < m) {f : ℕ → ℕ → ℤ} {B : ℕ → ℤ}
    (hB : ∀ i, 2*B i=(i:ℤ)*(2*m+1-i))
    (bc : ∀ i, 0 < i → i < 2*m+1 → 2*B i - B (i-1) - B (i+1) = 1)
    (hb : ∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 →
      x=0 ∨ x=2*m+1 ∨ y=0 ∨ y=2*m+1 → f x y=0)
    (hl : ∀ x y, 0 < x → x < 2*m+1 → 0 < y → y < 2*m+1 →
      4*f x y-f (x-1) y-f (x+1) y-f x (y-1)-f x (y+1) ≤ 2)
    (peak : ∃ a ≤ 2*m+1, ∃ b ≤ 2*m+1, 2*f a b=(m:ℤ)*(m+1)) :
    ∀ x, x ≤ 2*m+1 → (∀ y, y ≤ 2*m+1 → f x y ≤ B x) ∧
      ∃ y ≤ 2*m+1, f x y=B x := by
  obtain ⟨M,mz,me,hM,mc⟩ := row_maxima f hb hl
  have b0 : B 0=0 := by have a := hB 0; norm_num at a; omega
  have bN : B (2*m+1)=0 := by
    have a := hB (2*m+1)
    push_cast at a
    linarith
  obtain ⟨bd,rig⟩ := roof_alternative (N:=2*m+1) (d:=fun i => B i-M i) (by simp [b0,mz])
    (by simp [bN,me]) (by
      intro i hi hN
      have h₁ := bc i hi hN
      have h₂ := mc i hi hN
      omega)
  obtain ⟨a,ha,b,hbN,hp⟩ := peak
  have bmax (i : ℕ) : B i ≤ B m := by
    have f₁ := hB i
    have f₂ := hB m
    have u : 0 ≤ ((i:ℤ)-m)*((i:ℤ)-m-1) := by
      by_cases l : i ≤ m
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith
  have ab := bmax a
  have d := bd a ha
  have fm := (hM a ha).1 b hbN
  have bm : 2*B m=(m:ℤ)*(m+1) := by rw [hB]; ring
  have pos : 0 < (m:ℤ)*(m+1) := by positivity
  have ai : 0<a := by
    by_contra! z
    have az : a=0 := by omega
    rw [az,hb 0 b (by omega) hbN (by tauto)] at hp
    omega
  have al : a<2*m+1 := by
    by_contra! z
    have az : a=2*m+1 := by omega
    rw [az,hb (2*m+1) b le_rfl hbN (by tauto)] at hp
    omega
  have eqs := rig a ai al (by omega)
  intro x hx
  have xx := eqs x hx
  obtain ⟨ub,y,hy,ey⟩ := hM x hx
  exact ⟨fun y hy => by have := ub y hy; omega, y,hy,by omega⟩

end OMA.GridTriangle


namespace OMA.GridTriangle

/-- A subset of an integer interval closed under both nearest-neighbor steps
contains the entire interval as soon as it contains one point. -/
private theorem propagate_segment (P : ℕ → Prop) {N a : ℕ} (ha : 1 ≤ a) (aN:a ≤ N)
    (pa : P a) (step : ∀ x, 1 ≤ x → x ≤ N → P x → P (x-1) ∧ P (x+1)) :
    ∀ b, 1 ≤ b → b ≤ N → P b := by
  have up (r : ℕ) (hr : a+r ≤ N) : P (a+r) := by
    induction r with
    | zero => simpa using pa
    | succ r ih => exact (step (a+r) (by omega) (by omega) (ih (by omega))).2
  have down (r : ℕ) (hr : r < a) : P (a-r) := by
    induction r with
    | zero => simpa using pa
    | succ r ih =>
      have h := (step (a-r) (by omega) (by omega) (ih (by omega))).1
      simpa only [Nat.sub_sub] using h
  intro b hb hN
  rcases le_total a b with ab|ba
  · simpa only [show a+(b-a)=b by omega] using up (b-a) (by omega)
  · simpa only [show a-(a-b)=b by omega] using down (a-b) (by omega)

/-- If the row maxima have one-dimensional Laplacian one, every row is pinned
at the two middle columns and their immediate neighbors. The vertical upper
bound is only needed on the single row numbered m. -/
theorem central_columns {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℕ → ℤ} {B : ℕ → ℤ}
    (bd : ∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 →
      x=0 ∨ x=2*m+1 ∨ y=0 ∨ y=2*m+1 → f x y=0)
    (ends : B 0=0 ∧ B (2*m+1)=0)
    (positive : ∀ x, 1 ≤ x → x ≤ 2*m → 0 < B x)
    (row : ∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 → f x y ≤ B x)
    (attain : ∀ x, 1 ≤ x → x ≤ 2*m → ∃ y ≤ 2*m+1, f x y=B x)
    (curv : ∀ x, 1 ≤ x → x ≤ 2*m → 2*B x-B (x-1)-B (x+1)=1)
    (column : ∀ y, y ≤ 2*m+1 → f m y ≤ B y)
    (peaks : ∀ y, y ≤ 2*m+1 → B m ≤ B y → y=m ∨ y=m+1)
    (lapUpper : ∀ x y, 1 ≤ x → x ≤ 2*m → 1 ≤ y → y ≤ 2*m →
      4*f x y-f (x-1) y-f (x+1) y-f x (y-1)-f x (y+1) ≤ 2) :
    (∀ x, x ≤ 2*m+1 → f x m=B x ∧ f x (m+1)=B x) ∧
    (∀ x, 1 ≤ x → x ≤ 2*m → f x (m-1)=B x-1 ∧ f x (m+2)=B x-1) := by
  have gaps (x y : ℕ) (hx:1 ≤ x) (xN:x ≤ 2*m) (hy:1 ≤ y) (yN:y ≤ 2*m)
      (peak:f x y=B x) :
      (B (x-1)-f (x-1) y)+(B (x+1)-f (x+1) y)+
        (B x-f x (y-1))+(B x-f x (y+1)) ≤ 1 := by
    have := lapUpper x y hx xN hy yN
    rw [peak] at this
    linarith [curv x hx xN]
  let strict (y:ℕ) := ∀ x, 1 ≤ x → x ≤ 2*m → f x y < B x
  have next (y z : ℕ) (hy:1 ≤ y) (yN:y ≤ 2*m) (left : y≠m) (right : y≠m+1)
      (adj : z=y-1 ∨ z=y+1) (old : strict z) : strict y := by
    intro x hx xN
    apply lt_of_le_of_ne (row x y (by omega) (by omega))
    intro peak
    have spread (a : ℕ) (ha:1 ≤ a) (aN:a ≤ 2*m) (amax : f a y=B a) :
        f (a-1) y=B (a-1) ∧ f (a+1) y=B (a+1) := by
      have g := gaps a y ha aN hy yN amax
      have l := row (a-1) y (by omega) (by omega)
      have r := row (a+1) y (by omega) (by omega)
      have p := row a (y-1) (by omega) (by omega)
      have q := row a (y+1) (by omega) (by omega)
      have low := old a ha aN
      rcases adj with rfl|rfl <;> omega
    have middle := propagate_segment (fun a => f a y=B a) hx xN peak spread m hm (by omega)
    have top := peaks y (by omega) (middle.ge.trans (column y (by omega)))
    exact top.elim left right
  have west (y : ℕ) (hy:y < m) : strict y := by
    induction y with
    | zero =>
      intro x hx xN
      rw [bd x 0 (by omega) (by omega) (by tauto)]
      exact positive x hx xN
    | succ y ih =>
      exact next (y+1) y (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (ih (by omega))
  have east' (r : ℕ) (hr : r < m) : strict (2*m+1-r) := by
    induction r with
    | zero =>
      simp only [Nat.sub_zero]
      intro x hx xN
      rw [bd x (2*m+1) (by omega) (by omega) (by tauto)]
      exact positive x hx xN
    | succ r ih =>
      exact next (2*m+1-(r+1)) (2*m+1-r) (by omega) (by omega) (by omega)
        (by omega) (Or.inr (by omega)) (ih (by omega))
  have east (y : ℕ) (hy:m+1 < y) (yN:y ≤ 2*m+1) : strict y := by
    simpa only [show 2*m+1-(2*m+1-y)=y by omega] using east' (2*m+1-y) (by omega)
  have pin (x : ℕ) (hx:1 ≤ x) (xN:x ≤ 2*m) :
      (f x m=B x ∧ f x (m+1)=B x) ∧
      (f x (m-1)=B x-1 ∧ f x (m+2)=B x-1) := by
    have w := west (m-1) (by omega) x hx xN
    have e := east (m+2) (by omega) (by omega) x hx xN
    obtain ⟨y,yN,att⟩ := attain x hx xN
    have which : y=m ∨ y=m+1 := by
      by_contra! neither
      rcases lt_or_ge y m with l|ge
      · exact (west y l x hx xN).ne att
      · exact (east y (by omega) yN x hx xN).ne att
    have center (t : ℕ) (ht:1 ≤ t) (tN:t ≤ 2*m) (p:f x t=B x) :
        2*B x - f x (t-1) - f x (t+1) ≤ 1 := by
      have g := gaps x t hx xN ht tN p
      linarith [row (x-1) t (by omega) (by omega),row (x+1) t (by omega) (by omega)]
    have pair : f x m=B x ∧ f x (m+1)=B x := by
      rcases which with rfl|rfl
      · have g := center y hm (by omega) att
        have u := row x (y+1) (by omega) (by omega)
        omega
      · have g := center (m+1) (by omega) (by omega) att
        rw [Nat.add_sub_cancel,show m+1+1=m+2 by omega] at g
        have u := row x m (by omega) (by omega)
        omega
    have a := center m hm (by omega) pair.1
    have b := center (m+1) (by omega) (by omega) pair.2
    rw [Nat.add_sub_cancel,show m+1+1=m+2 by omega] at b
    exact ⟨pair,by omega,by omega⟩
  constructor
  · intro x hN
    by_cases bound : x=0 ∨ x=2*m+1
    · rcases bound with rfl|rfl <;>
        rw [bd _ m (by omega) (by omega) (by tauto),bd _ (m+1) (by omega) (by omega) (by tauto)]
      · simp [ends.1]
      · simp [ends.2]
    · exact (pin x (by omega) (by omega)).1
  · intro x hx xN
    exact (pin x hx xN).2

end OMA.GridTriangle
namespace OMA.GridTriangle

/-- Every field containing a cell at the sharp height has the same explicit
values throughout its northwest quadrant. Other quadrants follow by reflection. -/
theorem peak_quadrant {m : ℕ} (hm : 3 ≤ m) {f : ℕ → ℕ → ℤ}
    (hb : ∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 →
      x=0 ∨ x=2*m+1 ∨ y=0 ∨ y=2*m+1 → f x y=0)
    (hl : ∀ x y, 0 < x → x < 2*m+1 → 0 < y → y < 2*m+1 →
      0 ≤ 4*f x y-f (x-1) y-f (x+1) y-f x (y-1)-f x (y+1) ∧
      4*f x y-f (x-1) y-f (x+1) y-f x (y-1)-f x (y+1) ≤ 2)
    (peak : ∃ a ≤ 2*m+1, ∃ b ≤ 2*m+1, 2*f a b=(m:ℤ)*(m+1)) :
    ∀ x y, x ≤ m → y ≤ m →
      2*f x y=2*(x:ℤ)*y - max 0 ((x:ℤ)+y-m)*(max 0 ((x:ℤ)+y-m)-1) := by
  obtain ⟨B, b0, bN, bc, dbl, bmax⟩ := even_envelope m
  have pos (x : ℕ) (hx : 1 ≤ x) (hN : x ≤ 2*m) : 0 < B x := by
    have a := dbl x
    have p : 0 < (x:ℤ)*(2*m+1-x) := mul_pos (by omega) (by omega)
    omega
  have inner {v : ℕ → ℕ → ℤ}
      (bd : ∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 →
        x=0 ∨ x=2*m+1 ∨ y=0 ∨ y=2*m+1 → v x y=0)
      (up : ∀ x y, 0 < x → x < 2*m+1 → 0 < y → y < 2*m+1 →
        4*v x y-v (x-1) y-v (x+1) y-v x (y-1)-v x (y+1) ≤ 2)
      (att : ∃ a ≤ 2*m+1, ∃ b ≤ 2*m+1, 2*v a b=(m:ℤ)*(m+1)) :
      (∀ x, x ≤ 2*m+1 → v x m=B x) ∧
      (∀ x, 1 ≤ x → x ≤ 2*m → v x (m-1)=B x-1) := by
    have rows := row_contact (m:=m) (by omega) dbl bc bd up att
    have tbd : ∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 →
        x=0 ∨ x=2*m+1 ∨ y=0 ∨ y=2*m+1 → v y x=0 := by
      intro x y hx hy h; exact bd y x hy hx (by tauto)
    have tup : ∀ x y, 0 < x → x < 2*m+1 → 0 < y → y < 2*m+1 →
      4*v y x-v y (x-1)-v y (x+1)-v (y-1) x-v (y+1) x ≤ 2 := by
      intro x y hx hxN hy hyN; linarith [up y x hy hyN hx hxN]
    obtain ⟨a,ha,b,hb',hp⟩ := att
    have cols := row_contact (m:=m) (f:=fun x y => v y x) (by omega) dbl bc tbd tup
      ⟨b,hb',a,ha,hp⟩
    obtain ⟨a₁,a₂⟩ := central_columns (m:=m) (by omega) bd ⟨b0,bN⟩ pos
      (fun x y hx hy => (rows x hx).1 y hy) (fun x hx hN => (rows x (by omega)).2)
      (fun x h₁ h₂ => bc x h₁ (by omega)) (fun y hy => (cols y hy).1 m (by omega))
      (fun y _ => bmax y) (fun x y hx hxN hy hyN => up x y hx (by omega) hy (by omega))
    exact ⟨fun x hx => (a₁ x hx).1,fun x hx hN => (a₂ x hx hN).1⟩
  have up := fun x y hx hxN hy hyN => (hl x y hx hxN hy hyN).2
  obtain ⟨c,c'⟩ := inner hb up peak
  have row : ∀ y, y ≤ 2*m+1 → f m y=B y := by
    have bt : ∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 →
      x=0 ∨ x=2*m+1 ∨ y=0 ∨ y=2*m+1 → f y x=0 := by
      intro x y hx hy h; exact hb y x hy hx (by tauto)
    have ut : ∀ x y, 0 < x → x < 2*m+1 → 0 < y → y < 2*m+1 →
        4*f y x-f y (x-1)-f y (x+1)-f (y-1) x-f (y+1) x ≤ 2 := by
      intro x y hx hxN hy hyN; linarith [up y x hy hyN hx hxN]
    obtain ⟨a,ha,b,hb',hp⟩ := peak
    exact (inner (v:=fun x y => f y x) bt ut ⟨b,hb',a,ha,hp⟩).1
  let v := fun x y => f x (m-y)
  let G := fun x y : ℕ => 2*(x:ℤ)*((m:ℤ)-y) - max 0 ((x:ℤ)-y)*(max 0 ((x:ℤ)-y)-1)
  have base (x y : ℕ) (hx : x ≤ m) (hy : y ≤ m) (b : x=0 ∨ x=m ∨ y=0 ∨ y=m) :
      2*v x y=G x y := by
    dsimp [v,G]
    rcases b with b|b|b|b
    · subst x
      rw [hb 0 (m-y) (by omega) (by omega) (by tauto)]
      simp
    · subst x
      rw [row (m-y) (by omega), dbl, Nat.cast_sub hy, max_eq_right (by omega : 0 ≤ (m:ℤ)-y)]
      ring
    · subst y
      simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
      rw [c x (by omega), dbl, max_eq_right (by positivity : 0 ≤ (x:ℤ))]
      ring
    · subst y
      simp only [Nat.sub_self,sub_self,mul_zero]
      rw [hb x 0 (by omega) (by omega) (by tauto), max_eq_left (by omega : (x:ℤ)-m ≤ 0)]
      ring
  have pin (x : ℕ) (hx : x ≤ m) : 2*v x 1=G x 1 := by
    by_cases z : x=0
    · exact base x 1 hx (by omega) (by tauto)
    dsimp [v,G]
    rw [c' x (by omega) (by omega)]
    rw [max_eq_right (by omega : 0 ≤ (x:ℤ)-1)]
    nlinarith [dbl x]
  have lap (x y : ℕ) (hx : 0<x) (hxN : x < m) (hy : 0<y) (hyN : y < m) :
      0 ≤ 4*v x y-v (x-1) y-v (x+1) y-v x (y-1)-v x (y+1) ∧
      4*v x y-v (x-1) y-v (x+1) y-v x (y-1)-v x (y+1) ≤ 2 := by
    dsimp [v]
    rw [show m-(y-1)=(m-y)+1 by omega, show m-(y+1)=(m-y)-1 by omega]
    have h := hl x (m-y) hx (by omega) (by omega) (by omega)
    constructor <;> linarith [h.1,h.2]
  have value := extremal_quadrant (m:=m) (f:=v) (G:=G) hm (fun _ _ => rfl) base pin lap
  intro x y hx hy
  have a := value x (m-y) hx (by omega)
  dsimp [v,G] at a
  rw [Nat.cast_sub hy, show m-(m-y)=y by omega, show (x:ℤ)-(m-y)=(x:ℤ)+y-m by ring] at a
  linarith

end OMA.GridTriangle
namespace OMA.GridTriangle

/-- Two peak-attaining fields coincide throughout the full square. Reflection preserves
both the discrete Laplacian and attainment, so the quadrant identity applies at every cell. -/
theorem peak_unique {m : ℕ} (hm : 3 ≤ m) :
    let good (q : ℕ → ℕ → ℤ) :=
      (∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 →
        x=0 ∨ x=2*m+1 ∨ y=0 ∨ y=2*m+1 → q x y=0) ∧
      (∀ x y, 0<x → x<2*m+1 → 0<y → y<2*m+1 →
        0 ≤ 4*q x y-q (x-1) y-q (x+1) y-q x (y-1)-q x (y+1) ∧
        4*q x y-q (x-1) y-q (x+1) y-q x (y-1)-q x (y+1) ≤ 2) ∧
      (∃ a ≤ 2*m+1, ∃ b ≤ 2*m+1, 2*q a b=(m:ℤ)*(m+1))
    ∀ {f g}, good f → good g → ∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 → f x y=g x y := by
  intro good
  have flip {q : ℕ → ℕ → ℤ} (h : good q) : good (fun x y => q (2*m+1-x) y) := by
    obtain ⟨bd,lap,pk⟩ := h
    refine ⟨?_,?_,?_⟩
    · intro x y hx hy br
      apply bd _ _ (by omega) hy
      omega
    · intro x y hx hN hy hyN
      have l := lap (2*m+1-x) y (by omega) (by omega) hy hyN
      dsimp only
      rw [show 2*m+1-(x-1) = 2*m+1-x+1 by omega,
        show 2*m+1-(x+1) = 2*m+1-x-1 by omega]
      constructor <;> linarith [l.1,l.2]
    · obtain ⟨a,ha,b,hb,p⟩ := pk
      exact ⟨2*m+1-a,by omega,b,hb,by simpa only [show 2*m+1-(2*m+1-a)=a by omega] using p⟩
  have swap {q : ℕ → ℕ → ℤ} (h : good q) : good (fun x y => q y x) := by
    obtain ⟨bd,lap,pk⟩ := h
    refine ⟨fun x y hx hy br => bd y x hy hx (by tauto),?_,?_⟩
    · intro x y hx hN hy hyN
      have l := lap y x hy hyN hx hN
      dsimp only
      constructor <;> linarith [l.1,l.2]
    · obtain ⟨a,ha,b,hb,p⟩ := pk
      exact ⟨b,hb,a,ha,p⟩
  have quad {f g : ℕ → ℕ → ℤ} (hf : good f) (hg : good g) (x y : ℕ)
      (hx : x ≤ m) (hy : y ≤ m) : f x y=g x y := by
    have F := peak_quadrant hm hf.1 hf.2.1 hf.2.2 x y hx hy
    have G := peak_quadrant hm hg.1 hg.2.1 hg.2.2 x y hx hy
    omega
  have half {f g : ℕ → ℕ → ℤ} (hf : good f) (hg : good g) (x y : ℕ)
      (hx : x ≤ 2*m+1) (hy : y ≤ m) : f x y=g x y := by
    by_cases side : x ≤ m
    · exact quad hf hg x y side hy
    · simpa only [show 2*m+1-(2*m+1-x)=x by omega] using
        quad (flip hf) (flip hg) (2*m+1-x) y (by omega) hy
  intro f g hf hg x y hx hy
  by_cases side : y ≤ m
  · exact half hf hg x y hx side
  · simpa only [show 2*m+1-(2*m+1-y)=y by omega] using
      half (swap (flip (swap hf))) (swap (flip (swap hg))) x (2*m+1-y) hx (by omega)

end OMA.GridTriangle
namespace OMA.R_oeis_a395110_R1
open OMA.S_oeis_a395110

/-- Interpolate every binary curvature trace, using a fold along the diagonal
when a bit is set, and a flat extension when it is clear. -/
private theorem interpolate (n : ℕ) (b : Fin (n/2) → Bool) :
    ∃ u ∈ {u : ℕ × ℕ → ℤ | ((∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ)))}, ∀ i : Fin (n/2), 2*u (i.val+1,n/2) - u (i.val,n/2) - u (min (i.val+2) (n/2),n/2) = if b i then 1 else 0 := by
  let Plane : Type := ℕ → ℕ → ℤ
  let bit (a : ℤ) := 0 ≤ a ∧ a ≤ 1

  let bend (f : Plane) (i j : ℕ) := 2*f (i+1) j-f i j-f (i+2) j
  let gap (f : Plane) (i : ℕ) := f (i+1) (i+1)+f i i-2*f i (i+1)

  let Good (m : ℕ) (f : Plane) : Prop :=
    (∀ i j, f i j=f j i) ∧ (∀ j, f 0 j=0) ∧
    (∀ i j, m ≤ i → f i j=f m j) ∧ (∀ i j, bit (bend f i j)) ∧ (∀ i, bit (gap f i))
  have reflect_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i j, f i j=f j i := g.1
  have zero_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ j, f 0 j=0 := g.2.1
  have flat_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i j, m ≤ i → f i j=f m j := g.2.2.1
  have conv_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i j, bit (bend f i j) := g.2.2.2.1
  have seam_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i, bit (gap f i) := g.2.2.2.2

  let foldPair (f : Plane) (i j : ℕ) : ℤ :=
    (min i j : ℕ) + f (min i j) (max i j-1)

  have left_form (f : Plane) {i j : ℕ} (h : i ≤ j) :
      foldPair f i j = (i:ℤ)+f i (j-1) := by simp [foldPair,min_eq_left h,max_eq_right h]; omega

  have right_form (f : Plane) {i j : ℕ} (h : j ≤ i) :
      foldPair f i j = (j:ℤ)+f j (i-1) := by simp [foldPair,min_eq_right h,max_eq_left h]; omega

  have fold_sym (f : Plane) (i j : ℕ) : foldPair f i j=foldPair f j i := by
    simp only [foldPair,min_comm i j,max_comm i j]

  have fold_bend {m : ℕ} {f : Plane} (g : Good m f) (i j : ℕ) : bit (bend (foldPair f) i j) := by
    rcases lt_trichotomy (i+1) j with h|h|h
    · have e : bend (foldPair f) i j=bend f i (j-1) := by
        simp only [bend,left_form _ (show i+1 ≤ j by omega),left_form _ (show i ≤ j by omega),
          left_form _ (show i+2 ≤ j by omega),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
        ring
      rw [e]; exact (conv_of g) _ _
    · subst j
      have e : bend (foldPair f) i (i+1) = 1-gap f i := by
        dsimp only [bend]; rw [left_form _ le_rfl,left_form _ (show i ≤ i+1 by omega),right_form _ (show i+1 ≤ i+2 by omega)]
        simp only [Nat.add_sub_cancel,Nat.reduceSubDiff,Nat.cast_add,Nat.cast_one,gap]
        rw [(reflect_of g) (i+1) i]
        ring
      rw [e]; have := (seam_of g) i; dsimp [bit] at *; omega
    · by_cases iz : i=0
      · subst i; have eq : j=0 := by omega
        subst j; simp [bend,foldPair,zero_of g,bit]
      · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iz
        have e : bend (foldPair f) (a+1) j = bend f a j := by
          simp only [bend,right_form _ (show j ≤ a+1 by omega),right_form _ (show j ≤ a+1+1 by omega),
            right_form _ (show j ≤ a+1+2 by omega),Nat.add_sub_cancel]
          rw [(reflect_of g) j a,(reflect_of g) j (a+1)]
          rw [show a+1+2-1=a+2 by omega,(reflect_of g) j (a+2)]
          ring
        rw [e]; exact (conv_of g) _ _

  have fold_gap {m : ℕ} {f : Plane} (g : Good m f) (i : ℕ) : bit (gap (foldPair f) i) := by
    cases i with
    | zero => simp [gap,foldPair,(zero_of g), (reflect_of g) 1 0,bit]
    | succ a =>
      have e : gap (foldPair f) (a+1)=1-bend f a (a+1) := by
        dsimp only [gap]; rw [left_form _ le_rfl,left_form _ le_rfl,left_form _ (show a+1 ≤ a+1+1 by omega)]
        simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,bend]
        rw [(reflect_of g) (a+1) a,(reflect_of g) (a+1+1) (a+1)]
        rw [(reflect_of g) (a+1) (a+2)]
        ring
      rw [e]; have := (conv_of g) a (a+1); dsimp [bit] at *; omega

  let clip (k : ℕ) (f : Plane) (i j : ℕ) := f (min i k) (min j k)

  have flat_y {m : ℕ} {f : Plane} (g : Good m f) (i j : ℕ) (h : m ≤ j) :
      f i j=f i m := ((reflect_of g) i j).trans (((flat_of g) j i h).trans ((reflect_of g) m i))

  have fold_flat {m : ℕ} {f : Plane} (g : Good m f) {i j : ℕ} (h : m+1 ≤ i) (q : j ≤ m+1) :
      foldPair f i j=foldPair f (m+1) j := by
    rw [right_form _ (q.trans h),right_form _ q,Nat.add_sub_cancel,flat_y g j (i-1) (by omega)]

  have add_good {m : ℕ} {f : Plane} (g : Good m f) : Good (m+1) (clip (m+1) (foldPair f)) := by
    let t := m+1
    have eq (i j : ℕ) (h : j ≤ t) : clip t (foldPair f) i j=foldPair f i j := by
      simp only [clip,min_eq_left h]
      by_cases b : i ≤ t
      · rw [min_eq_left b]
      · rw [min_eq_right (by omega : t ≤ i),fold_flat g (by omega : m+1 ≤ i) h]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j; exact fold_sym .. 
    · intro j; simp [clip,foldPair,(zero_of g)]; omega
    · intro i j hi; simp [clip,min_eq_right hi]
    · intro i j
      have hj : min j t  ≤  t := min_le_right .. 
      have same (x : ℕ) : clip t (foldPair f) x j = foldPair f x (min j t) := by
        rw [←eq x (min j t) hj]; simp [clip]
      change bit (2*clip t (foldPair f) (i+1) j-clip t (foldPair f) i j-clip t (foldPair f) (i+2) j)
      rw [same,same,same]; exact fold_bend g i (min j t)
    · intro i
      by_cases h : i<t
      · change bit (gap (clip t (foldPair f)) i)
        dsimp only [gap]; rw [eq _ _ (by omega),eq _ _ (by omega),eq _ _ (by omega)]
        exact fold_gap g i
      · have hi : t ≤ i := by omega
        have hii : t ≤ i+1 := by omega
        change bit (gap (clip t (foldPair f)) i)
        simp [gap,clip,bit,min_eq_right hi,min_eq_right hii]; omega

  have skip_good {m : ℕ} {f : Plane} (g : Good m f) : Good (m+1) f := by
    refine ⟨(reflect_of g),(zero_of g),?_,(conv_of g),(seam_of g)⟩
    intro i j h
    exact ((flat_of g) i j (by omega)).trans ((flat_of g) (m+1) j (by omega)).symm

  let profile : (m : ℕ) → (Fin m → Bool) → Plane :=
    Nat.rec (motive := fun m => (Fin m → Bool) → Plane)
      (fun _ _ _ => (0 : ℤ))
      (fun m old b =>
        let f := old (fun i => b i.castSucc)
        if b (Fin.last m) then clip (m+1) (foldPair f) else f)
  have profile0 (b : Fin 0 → Bool) : profile 0 b = fun _ _ => (0 : ℤ) := rfl
  have profileS (m : ℕ) (b : Fin (m+1) → Bool) : profile (m+1) b =
      if b (Fin.last m) then clip (m+1) (foldPair (profile m (fun i => b i.castSucc)))
      else profile m (fun i => b i.castSucc) := rfl

  have profile_good (m : ℕ) (b : Fin m → Bool) : Good m (profile m b) := by
    induction m with
    | zero =>
      refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> simp [profile0,bend,gap,bit]
    | succ m ih =>
      rw [profileS]
      split
      · exact add_good (ih _)
      · exact skip_good (ih _)


  have clamp_arg {m : ℕ} {f : Plane} (g : Good m f) (i j k : ℕ) (lo : m ≤ k) :
      f (min i k) j=f i j := by
    by_cases le : i ≤ k
    · rw [min_eq_left le]
    · rw [min_eq_right (by omega : k ≤ i),(flat_of g) k j lo,(flat_of g) i j (by omega)]

  have profile_row (m : ℕ) (b : Fin (m+1) → Bool) (i : ℕ) :
      profile (m+1) b i (m+1) =
        profile m (fun j => b j.castSucc) i m + if b (Fin.last m) then ((min i (m+1) : ℕ) : ℤ) else (0:ℤ) := by
    let f := profile m (fun j => b j.castSucc)
    have g : Good m f := profile_good ..
    cases h : b (Fin.last m) with
    | false =>
      simp only [profileS,h,Bool.false_eq_true,if_false,add_zero]
      exact flat_y g i (m+1) (by omega)
    | true =>
      simp only [profileS,h,if_true,clip,min_self]
      rw [left_form _ (min_le_right ..),Nat.add_sub_cancel]
      change (min i (m+1):ℕ) + f (min i (m+1)) m = f i m + _
      rw [clamp_arg g i m (m+1) (by omega)]; ring

  have profile_bits (m : ℕ) (b : Fin m → Bool) (i : ℕ) (hi : i < m) :
      bend (profile m b) i m = if b ⟨i,hi⟩ then 1 else 0 := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      let f := profile m (fun j => b j.castSucc)
      have g : Good m f := profile_good ..
      simp only [bend,profile_row]
      by_cases h : i < m
      · have prev := ih (fun j => b j.castSucc) i h
        change 2*f (i+1) m - f i m - f (i+2) m = if b ⟨i,hi⟩ then 1 else 0 at prev
        simp only [min_eq_left (show i+1 ≤ m+1 by omega),min_eq_left (show i ≤ m+1 by omega),
          min_eq_left (show i+2 ≤ m+1 by omega),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
        cases b (Fin.last m) <;> simp only [Bool.false_eq_true,if_false,if_true] <;> dsimp [f] at prev <;> omega
      · have eq : i=m := by omega
        subst i
        change 2*(f (m+1) m+_) - (f m m+_) - (f (m+2) m+_) = _
        rw [(flat_of g) _ _ (by omega),(flat_of g) (m+2) _ (by omega)]
        simp only [min_self,min_eq_left (show m ≤ m+1 by omega),min_eq_right (show m+1 ≤ m+2 by omega),
          Nat.cast_add,Nat.cast_one]
        change _ = if b (Fin.last m) then 1 else 0
        cases b (Fin.last m) <;> simp <;> omega

  let depth (n i : ℕ) := min (n/2) (min i (n+1-i))
  let realize (n : ℕ) (b : Fin (n/2) → Bool) (p : ℕ × ℕ) : ℤ :=
    profile (n/2) b (depth n p.1) (depth n p.2)

  let valid (n : ℕ) (u : ℕ × ℕ → ℤ) :=
    (∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ))

  have direction {n i : ℕ} {f : Plane} (g : Good (n/2) f) (j : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) :
      bit (2*f (depth n i) j-f (depth n (i-1)) j-f (depth n (i+1)) j) := by
    let m := n/2
    have run (x : ℕ) (hx : 0 < x) :
        bit (2*f x j - f (x-1) j - f (min (x+1) m) j) := by
      rw [clamp_arg g (x+1) j m le_rfl]
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
      simpa [bend] using (conv_of g) a j
    by_cases left : i ≤ m
    · have a : depth n i=i := by dsimp [depth,m] at *; omega
      have b : depth n (i-1)=i-1 := by dsimp [depth,m] at *; omega
      have c : depth n (i+1)=min (i+1) m := by dsimp [depth,m] at *; omega
      rw [a,b,c]; exact run i lo
    · let x := n+1-i
      by_cases right : x ≤ m
      · have a : depth n i=x := by dsimp [depth,x,m] at *; omega
        have b : depth n (i-1)=min (x+1) m := by dsimp [depth,x,m] at *; omega
        have c : depth n (i+1)=x-1 := by dsimp [depth,x,m] at *; omega
        rw [a,b,c]
        have h := run x (by dsimp [x]; omega)
        dsimp [bit] at *; omega
      · have a : depth n i=m := by dsimp [depth,x,m] at *; omega
        have b : depth n (i-1)=m := by dsimp [depth,x,m] at *; omega
        have c : depth n (i+1)=m := by dsimp [depth,x,m] at *; omega
        rw [a,b,c]; dsimp [bit]; omega

  have realize_valid (n : ℕ) (b : Fin (n/2) → Bool) : valid n (realize n b) := by
    let f := profile (n/2) b
    have g : Good (n/2) f := profile_good ..
    constructor
    · intro i j outside
      have h : depth n i=0 ∨ depth n j=0 := by dsimp [depth]; omega
      change f (depth n i) (depth n j)=0
      rcases h with h|h
      · rw [h,(zero_of g)]
      · rw [h,(reflect_of g),(zero_of g)]
    · intro i j il ih jl jh
      have hx := direction g (depth n j) il ih
      have hy := direction g (depth n i) jl jh
      rw [(reflect_of g) (depth n j) (depth n i),(reflect_of g) (depth n (j-1)) _,(reflect_of g) (depth n (j+1)) _] at hy
      change 4*f (depth n i) (depth n j) - f (depth n (i-1)) (depth n j) -
         f (depth n (i+1)) (depth n j) - f (depth n i) (depth n (j-1)) -
         f (depth n i) (depth n (j+1)) ∈ ({0,1,2}:Set ℤ)
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; dsimp [bit] at *; omega

  let reading (n : ℕ) (u : ℕ × ℕ → ℤ) (i : Fin (n/2)) : ℤ :=
    2*u (i.val+1,n/2) - u (i.val,n/2) - u (min (i.val+2) (n/2),n/2)

  have realize_reading (n : ℕ) (b : Fin (n/2) → Bool) (i : Fin (n/2)) :
      reading n (realize n b) i=if b i then 1 else 0 := by
    let m := n/2
    let f := profile m b
    have g : Good m f := profile_good ..
    have small (j : ℕ) (hj : j ≤ m) : depth n j = j := by dsimp [depth,m] at *; omega
    have hi := i.isLt
    change 2*f (depth n (i.val+1)) (depth n m) - f (depth n i.val) (depth n m) -
      f (depth n (min (i.val+2) m)) (depth n m) = _
    rw [small m le_rfl,small _ (by dsimp [m]; omega),small _ (by dsimp [m]; omega),
      small _ (min_le_right ..),clamp_arg g _ _ _ le_rfl]
    exact profile_bits m b i.val hi

  exact ⟨realize n b,realize_valid n b,realize_reading n b⟩

private theorem trace_recovery (m : ℕ) (u v : ℕ → ℤ) (zero : u 0=v 0)
    (eq : ∀ i : Fin m, 2*u (i.val+1)-u i.val-u (min (i.val+2) m) =
                        2*v (i.val+1)-v i.val-v (min (i.val+2) m)) :
    ∀ j ≤ m, u j=v j := by
  let D := fun i => u (i+1)-u i-(v (i+1)-v i)
  have flat (i : ℕ) (hi : i < m) : D i=0 := by
    have pos : 0 < m := by omega
    apply Nat.decreasingInduction' (P:=fun j => D j=0) (n:=m-1) (m:=i) _ (by omega)
    · have h := eq ⟨m-1,by omega⟩
      change 2*u (m-1+1)-u (m-1)-u (min (m-1+2) m)=_ at h
      simp only [show m-1+1=m by omega, min_eq_right (show m ≤ m-1+2 by omega)] at h
      dsimp [D]; rw [show m-1+1=m by omega]; omega
    · intro j hj _ next
      have h := eq ⟨j,by omega⟩
      change 2*u (j+1)-u j-u (min (j+2) m)=2*v (j+1)-v j-v (min (j+2) m) at h
      rw [min_eq_left (by omega : j+2 ≤ m)] at h
      change u (j+2)-u (j+1)-(v (j+2)-v (j+1))=0 at next
      change u (j+1)-u j-(v (j+1)-v j)=0
      omega
  intro j hj
  induction j with
  | zero => exact zero
  | succ j ih =>
    have d := flat j (by omega)
    have left := ih (by omega)
    dsimp [D] at d; omega

/-- The only unresolved bit of the central trace is its last, linearly truncated difference. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ u : ℕ × ℕ → ℤ,
  (∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) →
  (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ)) →
  u (n/2,n/2)-u (n/2-1,n/2) ∈ ({0,1}:Set ℤ)

/-- For a nonzero central trace which ends in a bit, decide uniqueness away from the
already rigid sharp peak on an even square. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ u v : ℕ × ℕ → ℤ,
  (∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) →
  (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ)) →
  (∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → v (i,j)=0) →
  (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap v i j ∈ ({0,1,2}:Set ℤ)) →
  u (n/2,n/2) ≠ 0 →
  u (n/2,n/2)-u (n/2-1,n/2) ∈ ({0,1}:Set ℤ) →
  (n=2*(n/2) → 3≤n/2 → 2*u (n/2,n/2) ≠ ((n/2:ℕ):ℤ)*((n/2:ℕ)+1)) →
  (∀ i : Fin (n/2), u (i.val+1,n/2)=v (i.val+1,n/2)) → u=v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395110.main := by
  classical
  intro edge uniq
  let valid (n : ℕ) (u : ℕ × ℕ → ℤ) :=
    (∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ))
  have bd {n u} (h : valid n u) (x y : ℕ) (_ : x ≤ n+1) (_ : y ≤ n+1)
      (b : x=0 ∨ x=n+1 ∨ y=0 ∨ y=n+1) : u (x,y)=0 := h.1 x y (by omega)
  have lapBound {n u} (h : valid n u) (x y : ℕ) (hx : 1≤x) (hX : x≤n)
      (hy : 1≤y) (hY : y≤n) : 0 ≤ lap u x y ∧ lap u x y ≤ 2 := by
    have t := h.2 x y hx hX hy hY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at t
    omega
  have ax {n u} (h : valid n u) :=
    OMA.GridEnergy.axial_binary (f:=fun x y => u (x,y)) (bd h)
      (fun x y hx hX hy hY => lapBound h x y hx hX hy hY)
  have h₁ (n : ℕ) (_ : 1≤n) (u : ℕ × ℕ → ℤ) (hu : valid n u) (i : Fin (n/2)) :
      2*u (i.val+1,n/2)-u (i.val,n/2)-u (min (i.val+2) (n/2),n/2) ∈ ({0,1}:Set ℤ) := by
    have ii := i.isLt
    by_cases m : i.val+2≤n/2
    · rw [min_eq_left m]
      have z := (ax hu (i.val+1) (n/2) (by omega) (by omega) (by omega) (by omega)).1
      simp only [Nat.add_sub_cancel, show i.val+1+1=i.val+2 by omega] at z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · rw [min_eq_right (by omega)]
      have e := edge n (by omega) u hu.1 hu.2
      rw [show i.val+1=n/2 by omega,show i.val=n/2-1 by omega]
      convert e using 1; ring
  have zeroCenter {n u} (hn : 2≤n) (hu : valid n u) (hc : u (n/2,n/2)=0) : u=0 := by
    let m := n/2
    have row := OMA.GridTriangle.roof_alternative (N:=n+1) (d:=fun x => u (x,m))
      (hu.1 _ _ (by omega)) (hu.1 _ _ (by omega)) (fun i hi hiN => by
        have a := (ax hu i m (by omega) (by omega) (by dsimp [m]; omega) (by dsimp [m]; omega)).1
        omega)
    have r := row.2 m (by dsimp [m]; omega) (by dsimp [m]; omega) hc
    funext z
    obtain ⟨x,y⟩ := z
    by_cases ins : 1≤x ∧ x≤n ∧ 1≤y ∧ y≤n
    · have col := OMA.GridTriangle.roof_alternative (N:=n+1) (d:=fun j => u (x,j))
        (hu.1 _ _ (by omega)) (hu.1 _ _ (by omega)) (fun j hj hjN => by
          have a := (ax hu x j (by omega) (by omega) (by omega) (by omega)).2
          omega)
      exact col.2 m (by dsimp [m]; omega) (by dsimp [m]; omega) (r _ (by omega)) _ (by omega)
    · exact hu.1 _ _ ins
  have small {u} (hu : valid 1 u) : u=0 := by
    funext z
    obtain ⟨x,y⟩ := z
    by_cases inside : 1≤x ∧ x≤1 ∧ 1≤y ∧ y≤1
    · obtain rfl : x=1 := by omega
      obtain rfl : y=1 := by omega
      have a := lapBound hu 1 1 (by decide) (by decide) (by decide) (by decide)
      simp only [lap, Nat.sub_self, Nat.reduceAdd, hu.1 0 1 (by decide),
        hu.1 2 1 (by decide), hu.1 1 0 (by decide), hu.1 1 2 (by decide)] at a
      change u (1,1)=0
      omega
    · exact hu.1 _ _ inside
  have h₂ (n : ℕ) (hn : 1≤n) (u : ℕ × ℕ → ℤ) (hu : valid n u)
      (v : ℕ × ℕ → ℤ) (hv : valid n v)
      (same : ∀ i : Fin (n/2), u (i.val+1,n/2)=v (i.val+1,n/2)) : u=v := by
    by_cases hN : 2≤n
    · let m := n/2
      have hc : u (m,m)=v (m,m) := by
        have h := same ⟨m-1,by dsimp [m]; omega⟩
        simpa only [show m-1+1=m by dsimp [m]; omega] using h
      by_cases z : u (m,m)=0
      · exact (zeroCenter hN hu z).trans (zeroCenter hN hv (hc.symm.trans z)).symm
      by_cases peak : n=2*m ∧ 3 ≤ m ∧ 2*u (m,m)=(m:ℤ)*(m+1)
      · obtain ⟨ne,hm,he⟩ := peak
        have hvp : 2*v (m,m)=(m:ℤ)*(m+1) := hc ▸ he
        have both (q : ℕ × ℕ → ℤ) (hq : valid n q) (hp : 2*q (m,m)=(m:ℤ)*(m+1)) :
            (∀ x y, x ≤ 2*m+1 → y ≤ 2*m+1 →
              x=0 ∨ x=2*m+1 ∨ y=0 ∨ y=2*m+1 → q (x,y)=0) ∧
            (∀ x y, 0<x → x<2*m+1 → 0<y → y<2*m+1 → 0≤lap q x y ∧ lap q x y≤2) ∧
            (∃ a ≤ 2*m+1, ∃ b ≤ 2*m+1, 2*q (a,b)=(m:ℤ)*(m+1)) := by
          refine ⟨fun x y hx hy b => hq.1 x y (by omega),?_,m,by omega,m,by omega,hp⟩
          intro x y hx hxN hy hyN
          exact lapBound hq x y (by omega) (by omega) (by omega) (by omega)
        have sameSquare := OMA.GridTriangle.peak_unique (m:=m) hm
          (f:=fun x y => u (x,y)) (g:=fun x y => v (x,y)) (both u hu he) (both v hv hvp)
        funext z
        obtain ⟨x,y⟩ := z
        by_cases ins : 1≤x ∧ x≤n ∧ 1≤y ∧ y≤n
        · exact sameSquare x y (by omega) (by omega)
        · rw [hu.1 x y ins,hv.1 x y ins]
      · apply uniq n hN u v hu.1 hu.2 hv.1 hv.2 z (edge n hN u hu.1 hu.2) _ same
        intro ne hm hi
        apply peak
        exact ⟨ne,hm,hi⟩
    · obtain rfl : n=1 := by omega
      exact (small hu).trans (small hv).symm
  intro n hn
  let V := {u : ℕ × ℕ → ℤ | ((∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ)))}
  let obs (u : V) (i : Fin (n/2)) : ℤ :=
    2*u.val (i.val+1,n/2)-u.val (i.val,n/2)-u.val (min (i.val+2) (n/2),n/2)
  let code (u : V) (i : Fin (n/2)) : Bool := decide (obs u i=1)
  have bit_eq (u : V) (i : Fin (n/2)) : obs u i = if code u i then 1 else 0 := by
    have b := h₁ n hn u.val u.property i
    change obs u i ∈ ({0,1}:Set ℤ) at b
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at b
    rcases b with z | z <;> simp [code,z]
  have inj : Function.Injective code := by
    intro u v same
    have readings (i : Fin (n/2)) : obs u i=obs v i := by
      rw [bit_eq u i,bit_eq v i,congrFun same i]
    have zeros : u.val (0,n/2)=v.val (0,n/2) := by
      rw [u.property.1 0 (n/2) (by omega),v.property.1 0 (n/2) (by omega)]
    have rows := trace_recovery (n/2) (fun k => u.val (k,n/2)) (fun k => v.val (k,n/2)) zeros readings
    exact Subtype.ext (h₂ n hn _ u.property _ v.property (fun i => rows (i.val+1) (by have := i.isLt; omega)))
  have surj : Function.Surjective code := by
    intro b
    obtain ⟨u,vu,hit⟩ := interpolate n b
    refine ⟨⟨u,vu⟩,?_⟩
    funext i
    change decide (obs ⟨u,vu⟩ i=1)=b i
    have hit_i := hit i
    change obs ⟨u,vu⟩ i=(if b i then 1 else 0) at hit_i
    rw [hit_i]; cases b i <;> decide
  have bij := Equiv.ofBijective code ⟨inj,surj⟩
  change Nat.card V = 2^(n/2)
  simpa using Nat.card_congr bij

end OMA.R_oeis_a395110_R1
