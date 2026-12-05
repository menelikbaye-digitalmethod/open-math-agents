import OMAStatements.S_arxiv_2512_24832

open OMA.S_arxiv_2512_24832
namespace OMA.R_arxiv_2512_24832_R1

/-- The signed area contribution of an oriented edge in the disk is bounded
by a function of the canonical hyperbolic distance between its endpoints. -/
theorem disk_edge (p q : Disk) :
    |2 * Real.arctan ((p.val.1*q.val.2-p.val.2*q.val.1) /
      (1-p.val.1*q.val.1-p.val.2*q.val.2))| ≤
    2 * Real.arctan (Real.sqrt ((Real.cosh (hyperbolicDistance p q)-1)/2)) := by
  obtain ⟨⟨x,y⟩,hp⟩ := p
  obtain ⟨⟨u,v⟩,hq⟩ := q
  change x^2+y^2 < 1 at hp
  change u^2+v^2 < 1 at hq
  let E := (x-u)^2+(y-v)^2
  let P := (1-x^2-y^2)*(1-u^2-v^2)
  let s := 1-x*u-y*v
  let t := x*v-y*u
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hP : 0 < P := mul_pos (by linarith) (by linarith)
  have hs : 0 < s := by dsimp [s]; nlinarith [sq_nonneg (x-u), sq_nonneg (y-v)]
  have ht : t^2 ≤ E := by
    have h : 0 ≤ (1-(x^2+y^2))*E := mul_nonneg (by linarith) he
    dsimp [t,E] at *
    nlinarith [sq_nonneg (x*(x-u)+y*(y-v))]
  have hdiff : s^2-P=E-t^2 := by dsimp [s,t,P,E]; ring
  have hsq : (t/s)^2 ≤ E/P := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hs) hP]
    exact (mul_le_mul_of_nonneg_right ht hP.le).trans
      (mul_le_mul_of_nonneg_left (by linarith : P ≤ s^2) he)
  have ha : |t/s| ≤ Real.sqrt (E/P) := Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  have har : |Real.arctan (t/s)| ≤ Real.arctan (Real.sqrt (E/P)) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    apply abs_le.mpr
    exact ⟨by rw [← Real.arctan_neg]; exact Real.arctan_strictMono.monotone h₁,
      Real.arctan_strictMono.monotone h₂⟩
  change |2*Real.arctan (t/s)| ≤ 2*Real.arctan (Real.sqrt
    ((Real.cosh (Real.arcosh (1+2*E/P))-1)/2))
  have harg : 1 ≤ 1+2*E/P := by
    have h := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) hP.le
    linarith
  rw [Real.cosh_arcosh harg, show (1+2*E/P-1)/2=E/P by ring, abs_mul]
  simpa using mul_le_mul_of_nonneg_left har (by norm_num : (0:ℝ) ≤ 2)

/-- Summing oriented edge contributions also covers nonconvex boundaries. -/
theorem boundary_sum {n : ℕ} (p q : Fin n → Disk) (d : ℝ)
    (hd : ∀ i, hyperbolicDistance (p i) (q i) = d) :
    (∑ i, 2 * Real.arctan (((p i).val.1*(q i).val.2-(p i).val.2*(q i).val.1) /
      (1-(p i).val.1*(q i).val.1-(p i).val.2*(q i).val.2))) ≤
    (n : ℝ) * (2*Real.arctan (Real.sqrt ((Real.cosh d-1)/2))) := by
  calc
    _ ≤ ∑ _i : Fin n, 2*Real.arctan (Real.sqrt ((Real.cosh d-1)/2)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [hd i] using (le_abs_self _).trans (disk_edge (p i) (q i))
    _ = _ := by simp


/-- A bound on finite configurations passes to the canonical density. -/
theorem density_cap (d C : ℝ)
    (h : ∀ n : ℕ, 0 < n → (maxContacts d n : ℝ) ≤ C*n) :
    contactDensity d ≤ C := by
  unfold contactDensity
  apply csSup_le
  · exact ⟨(maxContacts d 1 : ℝ) / (1:ℕ), 1, by decide, rfl⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).2 (h n hn)

/-- In the generic charging argument, the triangle-area to edge ratio
34/125 yields this uniform bound, including the finite constant term. -/
theorem generic_charge {n b e A L area : ℝ} (hL : 0 < L)
    (hcount : 0 ≤ 2*n-2-b) (hratio : 34*L ≤ 125*A)
    (hlower : A*(2*n-2-b) ≤ area) (hupper : area ≤ b*L)
    (hcharge : 3*e+2*b+9 ≤ 8*n) : e ≤ (1136/477:ℝ)*n := by
  have h := mul_le_mul_of_nonneg_right hratio hcount
  have z : L*(34*(2*n-2-b)) ≤ L*(125*b) := by linarith
  have hb := (mul_le_mul_iff_right₀ hL).mp z
  linarith

/-- An exact rational elimination for the triangle-square diameter.
F counts excess face sizes, Q counts square faces, and B counts boundary
vertices incident with a bounded nontriangular face. -/
theorem exceptional_charge {n b e F Q B : ℝ}
    (he : e ≤ 3*n-3-b-F) (hi : n-b+B ≤ 4*F) (hc : n-b ≤ 3*F+Q)
    (ha : 2345*(2*n-2-b)+612*Q ≤ 7445*b-138*(b-B))
    (hB : 0 ≤ B) (hn : 0 ≤ n) : e ≤ (119/50:ℝ)*n := by
  linarith

/-- Dual multipliers for a two-constraint face-count bound, retaining the
finite correction K. The variables U,V,W are the coefficients of the area
inequality, and F counts excess face sizes. -/
theorem face_dual {n b e F m U V W K x y C : ℝ}
    (hn : 0 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : x+y*U=1) (hf : m*x+y*V=1)
    (hw : 3-C ≤ x+y*W) (hk : y*K ≤ 3)
    (hcount : n ≤ b+m*F) (harea : W*n-K ≤ U*b+V*F)
    (he : e ≤ 3*n-3-b-F) : e ≤ C*n := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hcount hx)
    (mul_le_mul_of_nonneg_left harea hy)
  have hid : x*(b+m*F)+y*(U*b+V*F) = b+F := by
    calc
      _ = (x+y*U)*b+(m*x+y*V)*F := by ring
      _ = _ := by rw [hb,hf]; ring
  rw [hid] at h
  have h' := mul_le_mul_of_nonneg_right hw hn
  linarith

/-- Compare each actual finite packing with the order-seven optimum. -/
def H1 : Prop := ∀ (n : ℕ), 0 < n → ∀ d : ℝ, 0 < d →
    ∀ centers : Fin n → Disk,
    (∀ i j, i ≠ j → d ≤ hyperbolicDistance (centers i) (centers j)) →
    {ij : Fin n × Fin n | ij.1 < ij.2 ∧
      hyperbolicDistance (centers ij.1) (centers ij.2) = d}.ncard ≤
    maxContacts orderSevenDiameter n

/-- Generic band. The polygon certificate consists of oriented contact edges,
a lower bound on the enclosed area, and the interior-vertex charge count.
Below 13/20 use either the single or the two-rhombus charge, with face
coefficient 3 or 8/3. The variables x,y certify their linear combination. -/
def H2 : Prop := (∀ d : ℝ, 13/20 ≤ d → d ≤ 2/3 → ∀ n : ℕ, 0 < n →
    maxContacts d n ≤ n ∨
    ∃ (b : ℕ) (p q : Fin b → Disk) (A : ℝ),
      (∀ i, hyperbolicDistance (p i) (q i) = d) ∧
      0 < 2*Real.arctan (Real.sqrt ((Real.cosh d-1)/2)) ∧
      34*(2*Real.arctan (Real.sqrt ((Real.cosh d-1)/2))) ≤ 125*A ∧
      0 ≤ 2*(n:ℝ)-2-b ∧
      A*(2*(n:ℝ)-2-b) ≤ ∑ i, 2*Real.arctan
        (((p i).val.1*(q i).val.2-(p i).val.2*(q i).val.1) /
          (1-(p i).val.1*(q i).val.1-(p i).val.2*(q i).val.2)) ∧
      3*(maxContacts d n:ℝ)+2*b+9 ≤ 8*n) ∧
    (∀ d : ℝ, 547858/1000000 ≤ d → d ≤ 13/20 →
      ∃ m U V W K x y : ℝ, (m=3 ∨ m=8/3) ∧ 0 ≤ x ∧ 0 ≤ y ∧ x+y*U=1 ∧ m*x+y*V=1 ∧
        3-(238196599/100000000:ℝ) ≤ x+y*W ∧ y*K ≤ 3 ∧
        ∀ n : ℕ, 0 < n → maxContacts d n ≤ n ∨ ∃ b F : ℕ,
          (n:ℝ) ≤ b+m*F ∧ W*n-K ≤ U*b+V*F ∧
          (maxContacts d n:ℝ) ≤ 3*n-3-b-F)

/-- Triangle-square band. The last inequality combines a lower bound from
square faces with the loss of boundary area at purely triangular vertices. -/
def H3 : Prop := ∀ d : ℝ, 76217/100000 ≤ d → d ≤ 76218/100000 →
    ∀ n : ℕ, 0 < n → maxContacts d n ≤ n ∨
    ∃ b F Q B : ℕ,
      (maxContacts d n:ℝ) ≤ 3*n-3-b-F ∧
      (n:ℝ)-b+B ≤ 4*F ∧ (n:ℝ)-b ≤ 3*F+Q ∧
      2345*(2*(n:ℝ)-2-b)+612*Q ≤ 7445*(b:ℝ)-138*((b:ℝ)-B)

/-- The order-seven lower benchmark, and the strict comparison at diameters
outside the two geometric bands. -/
def H4 : Prop := (2381966/1000000 : ℝ) ≤ contactDensity orderSevenDiameter ∧
    ∀ d : ℝ, 0 < d → d ≠ orderSevenDiameter →
    (d < 547858/1000000 ∨ 2/3 < d) → (d < 76217/100000 ∨ 76218/100000 < d) →
    contactDensity d < contactDensity orderSevenDiameter

theorem generic_band (h : H2) {d : ℝ} (h₁ : 13/20 ≤ d) (h₂ : d ≤ 2/3) :
    contactDensity d ≤ (1136/477:ℝ) := by
  apply density_cap
  intro n hn
  rcases h.1 d h₁ h₂ n hn with hsmall | ⟨b,p,q,A,hd,hL,hr,hb,ha,hc⟩
  · have hx : (maxContacts d n:ℝ) ≤ n := by exact_mod_cast hsmall
    have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  exact generic_charge hL hb hr ha (boundary_sum p q d hd) hc

theorem marked_rhombus_band (h : H2) {d : ℝ}
    (h₁ : 547858/1000000 ≤ d) (h₂ : d ≤ 13/20) :
    contactDensity d ≤ (238196599/100000000:ℝ) := by
  obtain ⟨m,U,V,W,K,x,y,_,hx,hy,hb,hf,hw,hk,hcounts⟩ := h.2 d h₁ h₂
  apply density_cap
  intro n hn
  rcases hcounts n hn with hsmall | ⟨b,F,hi,ha,he⟩
  · have hx' : (maxContacts d n:ℝ) ≤ n := by exact_mod_cast hsmall
    have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  exact face_dual (Nat.cast_nonneg _) hx hy hb hf hw hk hi ha he

theorem triangle_square_band (h : H3) {d : ℝ} (h₁ : 76217/100000 ≤ d)
    (h₂ : d ≤ 76218/100000) : contactDensity d ≤ (119/50:ℝ) := by
  apply density_cap
  intro n hn
  rcases h d h₁ h₂ n hn with hsmall | ⟨b,F,Q,B,he,hi,hc,ha⟩
  · have hx : (maxContacts d n:ℝ) ≤ n := by exact_mod_cast hsmall
    have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  exact exceptional_charge he hi hc ha (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2512_24832.main := by
  intro hf hg hs hrest
  obtain ⟨hbenchmark,hr⟩ := hrest
  constructor
  · intro n hn d hd
    unfold maxContacts
    apply csSup_le'
    rintro e ⟨p,hp,rfl⟩
    exact hf n hn d hd p hp
  · intro d hd hne
    by_cases g : 547858/1000000 ≤ d ∧ d ≤ 2/3
    · by_cases k : 13/20 ≤ d
      · have h := generic_band hg k g.2
        linarith
      · have h := marked_rhombus_band hg g.1 (le_of_not_ge k)
        linarith
    by_cases s : 76217/100000 ≤ d ∧ d ≤ 76218/100000
    · have h := triangle_square_band hs s.1 s.2
      linarith
    apply hr d hd hne
    · exact (not_and_or.mp g).imp lt_of_not_ge lt_of_not_ge
    · exact (not_and_or.mp s).imp lt_of_not_ge lt_of_not_ge

end OMA.R_arxiv_2512_24832_R1

