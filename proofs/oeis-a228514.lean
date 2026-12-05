import OMAStatements.S_oeis_a228514

/-!
The Hankel entries are moments of the six Laurent monomials $x_i/x_j$ with $i ≠ j$.
e j).
The constant-term form of MacMahon's identity gives a binomial sum for those moments.
Their divisibility and the Pascal change of basis determine the two determinants.
-/

namespace Proof_S_oeis_a228514
open Finset
open AddMonoidAlgebra

noncomputable section

abbrev Ex := ℤ × ℤ × ℤ
abbrev Pol := AddMonoidAlgebra ℤ Ex

def mon (a b c : ℤ) (r : ℤ := 1) : Pol := single (a,b,c) r

def cf (a : Ex) : Pol →+ ℤ where
  toFun f := f.coeff a
  map_zero' := by simp
  map_add' := by simp

@[simp] lemma cf_mon (a : Ex) (x y z r : ℤ) :
    cf a (mon x y z r) = if a = (x,y,z) then r else 0 := by
  change (single (x,y,z) r : Pol).coeff a = _
  simp [Finsupp.single_apply, eq_comm]

lemma mon_mul (x y z r a b c s : ℤ) :
    mon x y z r * mon a b c s = mon (x+a) (y+b) (z+c) (r*s) := by
  rw [mon, mon, single_mul_single]
  rfl

lemma mon_pow (x y z r : ℤ) (n : ℕ) :
    mon x y z r ^ n = mon (n*x) (n*y) (n*z) (r^n) := by
  simp [mon, single_pow, Prod.smul_mk]

lemma cast_mul_mon (n : ℕ) (x y z r : ℤ) :
    (n : Pol) * mon x y z r = mon x y z (n*r) := by
  have h : (n : Pol) = mon 0 0 0 n := by
    ext q
    simp [mon, coeff_natCast]
    rfl
  rw [h, mon_mul]
  simp

lemma mon_mul_cast (n : ℕ) (x y z r : ℤ) :
    mon x y z r * (n : Pol) = mon x y z (r*n) := by
  rw [mul_comm, cast_mul_mon, mul_comm (n : ℤ)]

lemma cf_mul_mon (a : Ex) (f : Pol) (x y z r : ℤ) :
    cf a (mon x y z r * f) = r * cf (a - (x,y,z)) f := by
  change (single (x,y,z) r * f).coeff a = _
  apply coeff_single_mul_eq_mul_coeff
  intro m _
  rw [add_comm, ← eq_sub_iff_add_eq]

lemma cf_smul (a : Ex) (n : ℕ) (f : Pol) :
    cf a ((n : Pol) * f) = (n : ℤ) * cf a f := by
  have h : (n : Pol) = mon 0 0 0 n := rfl
  rw [h, cf_mul_mon]
  change (n : ℤ) * cf (a - 0) f = _
  rw [sub_zero]


def P₁ : Pol := mon (-1) 1 0 + mon (-1) 0 1
def P₂ : Pol := mon 1 (-1) 0 + mon 0 (-1) 1
def P₃ : Pol := mon 1 0 (-1) + mon 0 1 (-1)
def S : Pol := P₁ + P₂ + P₃
def T : Pol := S + 3

lemma p_product : P₁ * P₂ * P₃ = S + 2 := by
  simp only [P₁, P₂, P₃, S, add_mul, mul_add, mon_mul]
  have h : (mon 0 0 0 : Pol) = 1 := by rfl
  norm_num
  rw [h]
  ring

def G (a b c : ℕ) : ℤ := cf 0 (P₁^a * P₂^b * P₃^c)

lemma g_step (a b c : ℕ) :
    G (a+1) (b+1) (c+1) = G (a+1) b c + G a (b+1) c + G a b (c+1) + 2 * G a b c := by
  simp only [G, pow_succ]
  have h : P₁ ^ a * P₁ * (P₂ ^ b * P₂) * (P₃ ^ c * P₃) =
      (P₁*P₂*P₃) * (P₁^a * P₂^b * P₃^c) := by ring
  rw [h, p_product, S]
  have h' : (P₁ + P₂ + P₃ + 2) * (P₁ ^ a * P₂ ^ b * P₃ ^ c) =
      P₁ ^ a * P₁ * P₂ ^ b * P₃ ^ c + P₁ ^ a * (P₂ ^ b * P₂) * P₃ ^ c +
      P₁ ^ a * P₂ ^ b * (P₃ ^ c * P₃) + (P₁ ^ a * P₂ ^ b * P₃ ^ c + P₁ ^ a * P₂ ^ b * P₃ ^ c) := by ring
  rw [h']
  simp only [map_add]
  ring

def Q : Pol := mon 1 1 0 + mon 1 0 1 + mon 0 1 1 + mon 1 1 1 2
def geom (N : ℕ) : Pol := ∑ k ∈ range (N+1), Q^k

lemma geom_step (N : ℕ) : geom (N+1) = 1 + Q * geom N := by
  unfold geom
  rw [sum_range_succ']
  simp [pow_succ', mul_sum, add_comm]

lemma q_step (a : Ex) (f : Pol) :
    cf a (Q * f) = cf (a - (1,1,0)) f + cf (a - (1,0,1)) f +
      cf (a - (0,1,1)) f + 2 * cf (a - (1,1,1)) f := by
  simp [Q, add_mul, cf_mul_mon]

lemma cf_one (a : Ex) : cf a 1 = if a = 0 then 1 else 0 := by
  change cf a (mon 0 0 0) = _
  rw [cf_mon]
  rfl

lemma cf_geom_neg (N : ℕ) (a b c : ℤ) (h : a < 0 ∨ b < 0 ∨ c < 0) :
    cf (a,b,c) (geom N) = 0 := by
  induction N generalizing a b c with
  | zero =>
    have hn : ((a,b,c) : Ex) ≠ 0 := by
      intro hh
      simp at hh
      omega
    simp [geom, cf_one, hn]
  | succ N ih =>
    have hn : ((a,b,c) : Ex) ≠ 0 := by
      intro hh
      simp at hh
      omega
    rw [geom_step, map_add, cf_one, if_neg hn, q_step]
    change 0 + (cf (a-1,b-1,c-0) (geom N) + cf (a-1,b-0,c-1) (geom N) +
      cf (a-0,b-1,c-1) (geom N) + 2 * cf (a-1,b-1,c-1) (geom N)) = 0
    rw [ih _ _ _ (by omega), ih _ _ _ (by omega), ih _ _ _ (by omega), ih _ _ _ (by omega)]
    norm_num

def rotate : Ex →+ Ex where
  toFun t := (t.2.2,t.1,t.2.1)
  map_zero' := rfl
  map_add' := by intros; rfl

def rot : Pol →+* Pol := mapDomainRingHom ℤ rotate

@[simp] lemma rot_mon (a b c r : ℤ) : rot (mon a b c r) = mon c a b r := mapDomain_single

lemma cf_rot (a b c : ℤ) (f : Pol) : cf (c,a,b) (rot f) = cf (a,b,c) f := by
  change (mapDomain rotate f).coeff (rotate (a,b,c)) = f.coeff (a,b,c)
  rw [coeff_mapDomain, Finsupp.mapDomain_apply]
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
  change (z,x,y) = (w,u,v) at h
  simpa [Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using h

lemma g_rot (a b c : ℕ) : G a b c = G c a b := by
  unfold G
  change cf (0,0,0) _ = cf (0,0,0) _
  rw [← cf_rot 0 0 0]
  simp [P₁, P₂, P₃, mul_assoc, add_comm, mul_comm]

lemma geom_rot (N : ℕ) : rot (geom N) = geom N := by
  have h : rot Q = Q := by
    simp only [Q, map_add, rot_mon]
    ring
  simp [geom, h]

lemma cf_geom_rot (N : ℕ) (a b c : ℤ) : cf (a,b,c) (geom N) = cf (c,a,b) (geom N) := by
  rw [← cf_rot a b c, geom_rot]

lemma binom_mon (n : ℕ) (x y z a b c : ℤ) :
    (mon x y z + mon a b c)^n =
      ∑ k ∈ range (n+1), mon (k*x+(n-k:ℕ)*a) (k*y+(n-k:ℕ)*b)
        (k*z+(n-k:ℕ)*c) (n.choose k) := by
  rw [add_pow]
  apply sum_congr rfl
  intro k hk
  rw [mon_pow, mon_pow, mon_mul, mon_mul_cast]
  simp

lemma g_zero (b c : ℕ) : G 0 b c = if b = c then 1 else 0 := by
  simp only [G, pow_zero, one_mul, P₂, P₃, binom_mon, mul_sum, sum_mul, mon_mul, map_sum]
  let f (k l : ℕ) : ℤ :=
    cf 0 (mon ((k : ℤ) * 1 + (↑(b-k) : ℤ) * 0 + (l * 1 + (↑(c-l) : ℤ) * 0))
        (k * (-1) + (↑(b-k) : ℤ) * (-1) + (l * 0 + (↑(c-l) : ℤ) * 1))
        (k * 0 + (↑(b-k) : ℤ) * 1 + (l * (-1) + (↑(c-l) : ℤ) * (-1)))
        ((b.choose k : ℤ) * c.choose l))
  change (∑ l ∈ range (c+1), ∑ k ∈ range (b+1), f k l) = _
  have hz (k l : ℕ) (hk : k ≠ 0 ∨ l ≠ 0) : f k l = 0 := by
    unfold f
    rw [cf_mon, if_neg]
    intro h
    have h' := congrArg Prod.fst h
    change (0:ℤ) = k * 1 + (↑(b-k):ℤ) * 0 + (l * 1 + (↑(c-l):ℤ) * 0) at h'
    omega
  rw [sum_eq_single 0, sum_eq_single 0]
  · change f 0 0 = _
    have he : (0:Ex) = (0,-(b:ℤ)+c,(b:ℤ)+ -(c:ℤ)) ↔ b = c := by
      change ((0,0,0):Ex) = _ ↔ _
      simp only [Prod.mk.injEq, true_and]
      omega
    simp [f, cf_mon, he]
  · intro k _ hk
    exact hz k 0 (Or.inl hk)
  · simp
  · intro l _ hl
    exact sum_eq_zero fun k _ => hz k l (Or.inr hl)
  · simp

lemma geom_zero (N b c : ℕ) (h : b + c ≤ N) :
    cf (0,b,c) (geom N) = if b = c then 1 else 0 := by
  induction N generalizing b c with
  | zero =>
    obtain rfl : b = 0 := by omega
    obtain rfl : c = 0 := by omega
    simp [geom, cf_one]
  | succ N ih =>
    rw [geom_step, map_add, q_step]
    change cf (0,b,c) 1 + (cf (-1,(b:ℤ)-1,c) (geom N) +
      cf (-1,b,(c:ℤ)-1) (geom N) + cf (0,(b:ℤ)-1,(c:ℤ)-1) (geom N) +
      2 * cf (-1,(b:ℤ)-1,(c:ℤ)-1) (geom N)) = _
    rw [cf_geom_neg _ _ _ _ (by omega), cf_geom_neg _ _ _ _ (by omega),
      cf_geom_neg (N := N) (a := -1) (b := (b:ℤ)-1) (c := (c:ℤ)-1) (by omega),
      zero_add, mul_zero, add_zero]
    cases b with
    | zero => cases c with
      | zero =>
        have hz := cf_geom_neg N 0 (-1) (-1) (by omega)
        simpa [cf_one] using hz
      | succ c =>
        have hz := cf_geom_neg N 0 (-1) (c : ℤ) (by omega)
        simpa [cf_one, Prod.mk.injEq, Nat.cast_add, Nat.cast_one, show (↑c:ℤ)+1 ≠ 0 by omega] using hz
    | succ b => cases c with
      | zero =>
        have hz := cf_geom_neg N 0 (b : ℤ) (-1) (by omega)
        simpa [cf_one, Prod.mk.injEq, Nat.cast_add, Nat.cast_one, show (↑b:ℤ)+1 ≠ 0 by omega] using hz
      | succ c =>
        simpa [cf_one, Prod.mk.injEq, Nat.cast_add, Nat.cast_one, show (↑b:ℤ)+1 ≠ 0 by omega] using ih b c (by omega)
/-- The three-variable case of MacMahon's coefficient identity.
Both sides satisfy the same recurrence in the exponents, with the same values
when one exponent is zero. -/
lemma geom_eq_G (N a b c : ℕ) (h : a+b+c ≤ N) :
    cf (a,b,c) (geom N) = G a b c := by
  induction N generalizing a b c with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact (geom_zero 0 b c (by omega)).trans (g_zero b c).symm
  | succ N ih =>
    cases a with
    | zero => exact (geom_zero _ b c (by omega)).trans (g_zero b c).symm
    | succ a =>
      cases b with
      | zero =>
        rw [cf_geom_rot, cf_geom_rot, g_rot, g_rot]
        exact (geom_zero _ c (a+1) (by omega)).trans (g_zero _ _).symm
      | succ b =>
        cases c with
        | zero =>
          rw [cf_geom_rot, g_rot]
          exact (geom_zero _ (a+1) (b+1) (by omega)).trans (g_zero _ _).symm
        | succ c =>
          rw [geom_step, map_add, q_step, g_step]
          simp only [cf_one, Nat.cast_succ, Prod.mk_sub_mk, add_sub_cancel_right, sub_zero]
          change (if ((a:ℤ)+1, (b:ℤ)+1, (c:ℤ)+1) = (0:Ex) then 1 else 0) +
            (cf (a,b,(c:ℤ)+1) (geom N) + cf (a,(b:ℤ)+1,c) (geom N) +
             cf ((a:ℤ)+1,b,c) (geom N) + 2*cf (a,b,c) (geom N)) = _
          have hn : (((a:ℤ)+1,(b:ℤ)+1,(c:ℤ)+1) : Ex) ≠ 0 := by
            intro he
            have := congrArg Prod.fst he
            change (a:ℤ)+1 = 0 at this
            omega
          rw [if_neg hn, zero_add, ← Nat.cast_succ, ← Nat.cast_succ, ← Nat.cast_succ,
            ih _ _ _ (by omega), ih _ _ _ (by omega), ih _ _ _ (by omega), ih _ _ _ (by omega)]
          ring
def M (k : ℕ) : ℕ := (3*k).choose k * (2*k).choose k

lemma M_spec (k : ℕ) : k.factorial ^ 3 * M k = (3*k).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n:=3*k) (k:=k) (by omega)
  have h' := Nat.choose_mul_factorial_mul_factorial (n:=2*k) (k:=k) (by omega)
  rw [show 3*k-k = 2*k by omega] at h
  rw [show 2*k-k = k by omega] at h'
  rw [← h, ← h']
  unfold M
  ring

def Qterm : Fin 4 → Pol := ![mon 1 1 0, mon 1 0 1, mon 0 1 1, mon 1 1 1 2]

lemma cf_Qpow (n k : ℕ) : cf (n,n,n) (Q^k) =
    if n ≤ k ∧ 2*k ≤ 3*n then
      (k.choose (3*(k-n)) : ℤ) * M (k-n) * 2^(3*n-2*k)
    else 0 := by
  classical
  have hQ : Q = ∑ i, Qterm i := by simp [Q, Qterm, Fin.sum_univ_four]
  rw [hQ, Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  have h0 : Qterm 0 = mon 1 1 0 := rfl
  have h1 : Qterm 1 = mon 1 0 1 := rfl
  have h2 : Qterm 2 = mon 0 1 1 := rfl
  have h3 : Qterm 3 = mon 1 1 1 2 := rfl
  simp only [Fin.prod_univ_four, h0, h1, h2, h3, mon_pow, mon_mul, cast_mul_mon,
    cf_mon, one_pow, mul_one, one_mul, mul_zero, add_zero, zero_add]
  let w (f : Fin 4 → ℕ) : ℤ :=
    if ((n,n,n):Ex) = ((f 0 : ℤ)+(f 1 : ℤ)+(f 3 : ℤ),(f 0 : ℤ)+(f 2 : ℤ)+(f 3 : ℤ),(f 1 : ℤ)+(f 2 : ℤ)+(f 3 : ℤ))
      then Nat.multinomial univ f * (2:ℤ)^(f 3) else 0
  change ∑ f ∈ piAntidiag univ k, w f = _
  have hcoord (f : Fin 4 → ℕ) (hf : f ∈ piAntidiag univ k)
      (he : ((n,n,n):Ex) = ((f 0 : ℤ)+(f 1 : ℤ)+(f 3 : ℤ),(f 0 : ℤ)+(f 2 : ℤ)+(f 3 : ℤ),(f 1 : ℤ)+(f 2 : ℤ)+(f 3 : ℤ))) :
      n ≤ k ∧ 2*k ≤ 3*n ∧ f 0 = k-n ∧ f 1 = k-n ∧ f 2 = k-n ∧ f 3 = 3*n-2*k := by
    have hsum := (mem_piAntidiag.mp hf).1
    rw [Fin.sum_univ_four] at hsum
    simp only [Prod.mk.injEq] at he
    omega
  split_ifs with hnk
  · let r := k-n
    let d := 3*n-2*k
    let f : Fin 4 → ℕ := ![r,r,r,d]
    have hf : f ∈ piAntidiag univ k := by
      simp only [mem_piAntidiag, Fin.sum_univ_four, mem_univ, implies_true, and_true]
      change r+r+r+d = k
      dsimp [r,d]
      omega
    rw [sum_eq_single_of_mem f hf]
    · have he : ((n,n,n):Ex) = ((f 0 : ℤ)+(f 1 : ℤ)+(f 3 : ℤ),(f 0 : ℤ)+(f 2 : ℤ)+(f 3 : ℤ),(f 1 : ℤ)+(f 2 : ℤ)+(f 3 : ℤ)) := by
        change ((n,n,n):Ex) = ((r:ℤ)+r+d,(r:ℤ)+r+d,(r:ℤ)+r+d)
        simp only [Prod.mk.injEq]
        dsimp [r,d]
        omega
      unfold w
      rw [if_pos he]
      have hm := Nat.multinomial_spec (univ : Finset (Fin 4)) f
      rw [Fin.prod_univ_four, (mem_piAntidiag.mp hf).1] at hm
      change r.factorial * r.factorial * r.factorial * d.factorial * Nat.multinomial univ f = k.factorial at hm
      have hc := Nat.choose_mul_factorial_mul_factorial (n:=k) (k:=3*r) (by dsimp [r]; omega)
      rw [show k-3*r = d by dsimp [r,d]; omega] at hc
      rw [← M_spec] at hc
      have heq : Nat.multinomial univ f = k.choose (3*r) * M r := by
        apply Nat.eq_of_mul_eq_mul_left (n := r.factorial ^ 3 * d.factorial) (by positivity)
        calc
          _ = k.factorial := by convert hm using 1; ring
          _ = _ := by rw [← hc]; ring
      rw [heq]
      push_cast
      rfl
    · intro g hg hgf
      unfold w
      rw [if_neg]
      intro h
      obtain ⟨_,_,h0,h1,h2,h3⟩ := hcoord g hg h
      apply hgf
      funext i
      fin_cases i <;> assumption
  · apply sum_eq_zero
    intro f hf
    unfold w
    rw [if_neg]
    intro h
    obtain ⟨h1,h2,_⟩ := hcoord f hf h
    exact hnk ⟨h1,h2⟩

lemma Gdiag (n : ℕ) :
    G n n n = ∑ r ∈ range (n/2+1), ((n+r).choose (3*r):ℤ) * M r * 2^(n-2*r) := by
  rw [← geom_eq_G (3*n) n n n (by omega), geom, map_sum]
  have hsub : Ico n (n+n/2+1) ⊆ range (3*n+1) := by
    intro k hk
    simp only [mem_Ico, mem_range] at *
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range]
    simp only [show n+n/2+1-n = n/2+1 by omega]
    apply sum_congr rfl
    intro r hr
    rw [cf_Qpow, if_pos (by simp only [mem_range] at hr; omega)]
    simp only [Nat.add_sub_cancel_left]
    congr 2
    omega
  · intro k hk hk'
    rw [cf_Qpow, if_neg]
    simp only [mem_Ico] at hk'
    omega

def b (n : ℕ) : ℤ := cf 0 (S^n)

def d (n k : ℕ) : ℤ :=
  if 2*k ≤ n then (k.choose (n-2*k) : ℤ) * M k * 2^(n-2*k) else 0

lemma vandermonde (n k : ℕ) :
    (∑ j ∈ range (n+1), if 2*k ≤ j then n.choose j * k.choose (j-2*k) else 0) =
      (n+k).choose (3*k) := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ (fun j l => n.choose j * k.choose l)]
  let f (j : ℕ) := if 2*k ≤ j ∧ j ≤ 3*k then n.choose j * k.choose (j-2*k) else 0
  have hl : (∑ j ∈ range (n+1), if 2*k ≤ j then n.choose j * k.choose (j-2*k) else 0) =
      ∑ j ∈ range (n+1), f j := by
    apply sum_congr rfl
    intro j hj
    by_cases h : 2*k ≤ j
    · by_cases h' : j ≤ 3*k
      · simp [f, h, h']
      · simp [f, h, h', Nat.choose_eq_zero_of_lt (show k < j-2*k by omega)]
    · simp [f, h]
  have hr : (∑ j ∈ range (3*k+1), n.choose j * k.choose (3*k-j)) =
      ∑ j ∈ range (3*k+1), f j := by
    apply sum_congr rfl
    intro j hj
    have h' : j ≤ 3*k := by simpa using hj
    by_cases h : 2*k ≤ j
    · simp [f, h, h', Nat.choose_symm_of_eq_add (show k = (3*k-j)+(j-2*k) by omega)]
    · simp [f, h, Nat.choose_eq_zero_of_lt (show k < 3*k-j by omega)]
  rw [hl, hr]
  let m := min n (3*k)
  have hs₁ : range (m+1) ⊆ range (n+1) := range_mono (by dsimp [m]; omega)
  have hs₂ : range (m+1) ⊆ range (3*k+1) := range_mono (by dsimp [m]; omega)
  rw [← sum_subset hs₁, ← sum_subset hs₂]
  rotate_left
  · intro j hj hj'
    simp only [mem_range] at hj hj'
    have : 3*k < j := by dsimp [m] at hj'; omega
    simp [f, show ¬j ≤ 3*k by omega]
  · intro j hj hj'
    simp only [mem_range] at hj hj'
    have : n < j := by dsimp [m] at hj'; omega
    simp [f, Nat.choose_eq_zero_of_lt this]

lemma d_transform (n k : ℕ) :
    (∑ j ∈ range (n+1), d j k * 2^(n-j) * (n.choose j : ℤ)) =
      if 2*k ≤ n then ((n+k).choose (3*k):ℤ) * M k * 2^(n-2*k) else 0 := by
  by_cases h : 2*k ≤ n
  · rw [if_pos h, ← vandermonde, Nat.cast_sum, sum_mul, sum_mul]
    apply sum_congr rfl
    intro j hj
    have hle : j ≤ n := by simpa using hj
    by_cases hj' : 2*k ≤ j
    · rw [d, if_pos hj', if_pos hj', Nat.cast_mul]
      have hp : (2:ℤ)^(j-2*k) * 2^(n-j) = 2^(n-2*k) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        _ = ((n.choose j : ℤ) * k.choose (j-2*k)) * M k *
          ((2:ℤ)^(j-2*k) * 2^(n-j)) := by ring
        _ = _ := by rw [hp]
    · simp [d, hj']
  · rw [if_neg h]
    apply sum_eq_zero
    intro j hj
    have hle : j ≤ n := by simpa using hj
    simp [d, show ¬2*k ≤ j by omega]

/-- Removing the constant term 2 from the product of the three Laurent polynomials
changes the diagonal formula by a binomial inversion. -/
lemma b_eq_sum (n : ℕ) : b n = ∑ k ∈ range (n/2+1), d n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hEq : (S+2)^n = P₁^n * P₂^n * P₃^n := by
      rw [← p_product, mul_pow, mul_pow]
    have hDiag := congrArg (cf 0) hEq
    change cf 0 ((S+2)^n) = G n n n at hDiag
    rw [add_pow, map_sum, Gdiag] at hDiag
    have left : (∑ j ∈ range (n+1), cf 0 (S^j * (2:Pol)^(n-j) * (n.choose j:Pol))) =
        ∑ j ∈ range (n+1), b j * 2^(n-j) * (n.choose j:ℤ) := by
      apply sum_congr rfl
      intro j hj
      rw [show S^j * (2:Pol)^(n-j) * (n.choose j:Pol) =
        (n.choose j:Pol) * ((2:Pol)^(n-j) * S^j) by ring]
      rw [cf_smul, ← Nat.cast_ofNat (R:=Pol) (n:=2), ← Nat.cast_pow, cf_smul, Nat.cast_pow]
      simp only [Nat.cast_ofNat, b]
      ring
    rw [left] at hDiag
    have hsub (j : ℕ) (hj : j ≤ n) :
        (∑ k ∈ range (j/2+1), d j k) = ∑ k ∈ range (n/2+1), d j k := by
      apply sum_subset (range_mono (by omega))
      intro k hk hk'
      simp only [mem_range] at hk'
      simp [d, show ¬2*k ≤ j by omega]
    have hAlt : (∑ j ∈ range (n+1), (∑ k ∈ range (n/2+1), d j k) * 2^(n-j) * (n.choose j:ℤ)) =
        ∑ k ∈ range (n/2+1), ((n+k).choose (3*k):ℤ) * M k * 2^(n-2*k) := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      have hk' : k < n/2+1 := mem_range.mp hk
      rw [d_transform, if_pos (by omega)]
    rw [sum_range_succ] at hDiag hAlt
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at hDiag hAlt
    have hl : (∑ j ∈ range n, b j * 2^(n-j) * (n.choose j:ℤ)) =
        ∑ j ∈ range n, (∑ k ∈ range (n/2+1), d j k) * 2^(n-j) * (n.choose j:ℤ) := by
      apply sum_congr rfl
      intro j hj
      rw [ih j (mem_range.mp hj), hsub j (Nat.le_of_lt (mem_range.mp hj))]
    rw [hl] at hDiag
    omega

def U : Pol := mon (-1) 1 0
def V : Pol := mon 0 (-1) 1
def U' : Pol := mon 1 (-1) 0
def V' : Pol := mon 0 1 (-1)

lemma T_factor : T = (U*(V+1)+1)*(U'*(V'+1)+1) := by
  unfold T S P₁ P₂ P₃ U V U' V'
  simp only [add_mul, mul_add, mul_one, one_mul, mon_mul]
  norm_num
  have h : mon 0 0 0 = 1 := rfl
  rw [h]
  ring

lemma V_factor : V'+1 = V'*(V+1) := by
  simp only [V, V', mul_add, mul_one, mon_mul]
  norm_num
  have h : mon 0 0 0 = 1 := rfl
  rw [h, add_comm]

lemma cross_cf (k l : ℕ) : cf 0 (V' * (U*(V+1))^k * (U'*(V'+1))^l) =
    if k = l then ((2*k).choose (k+1) : ℤ) else 0 := by
  rw [V_factor, mul_pow, mul_pow, mul_pow]
  have h : V' * (U^k * (V+1)^k) * (U'^l * (V'^l * (V+1)^l)) =
      U^k * U'^l * V'^(l+1) * (V+1)^(k+l) := by rw [pow_succ, pow_add]; ring
  rw [h]
  unfold U U' V V'
  have hone : (1:Pol) = mon 0 0 0 := rfl
  rw [show mon 0 (-1) 1 + 1 = mon 0 (-1) 1 + mon 0 0 0 by rw [← hone], binom_mon]
  simp only [mon_pow, mul_sum, map_sum, mon_mul, one_pow, mul_one, one_mul, mul_zero, add_zero, zero_add]
  have hf (j : ℕ) :
      cf 0 (mon ((k:ℤ)*(-1)+(l:ℤ)) ((k:ℤ)+(l:ℤ)*(-1)+(↑(l+1):ℤ)+j*(-1))
          ((↑(l+1):ℤ)*(-1)+j) ((k+l).choose j)) =
      if k = l ∧ j = l+1 then ((k+l).choose j : ℤ) else 0 := by
    rw [cf_mon]
    congr 1
    change (((0,0,0):Ex) = _) = _
    apply propext
    simp only [Prod.mk.injEq]
    omega
  simp_rw [hf]
  by_cases hkl : k = l
  · subst l
    simp only [true_and, if_true]
    rw [sum_eq_single (k+1)]
    · simp [two_mul]
    · intro j _ hj; simp [hj]
    · intro hj
      rw [if_pos rfl]
      exact_mod_cast Nat.choose_eq_zero_of_lt (by simp at hj; omega)
  · simp [hkl]

lemma a_moment (n : ℕ) : cf 0 (V' * T^n) = OMA.S_oeis_a228514.a n := by
  rw [T_factor, mul_pow, add_pow, add_pow]
  simp only [one_pow, mul_one, mul_sum, sum_mul, map_sum]
  have step (k l : ℕ) :
      cf 0 (V' * (((U*(V+1))^k * (n.choose k:Pol)) *
        ((U'*(V'+1))^l * (n.choose l:Pol)))) =
      (n.choose k:ℤ)*(n.choose l:ℤ) * (if k = l then ((2*k).choose (k+1) : ℤ) else 0) := by
    rw [show V' * (((U*(V+1))^k * (n.choose k:Pol)) * ((U'*(V'+1))^l * (n.choose l:Pol))) =
      (n.choose k:Pol)*((n.choose l:Pol)*(V'*(U*(V+1))^k*(U'*(V'+1))^l)) by ring]
    rw [cf_smul, cf_smul, cross_cf]
    ring
  simp_rw [step]
  unfold OMA.S_oeis_a228514.a
  apply sum_congr rfl
  intro l hl
  rw [sum_eq_single_of_mem l hl]
  · simp [pow_two]
  · intro k hk hkl
    simp [hkl]

def negEx : Ex →+ Ex where
  toFun := Neg.neg
  map_zero' := neg_zero
  map_add' := neg_add

def invPol : Pol →+* Pol := mapDomainRingHom ℤ negEx

@[simp] lemma inv_mon (a b c r : ℤ) : invPol (mon a b c r) = mon (-a) (-b) (-c) r :=
  mapDomain_single

lemma cf_inv (f : Pol) : cf 0 (invPol f) = cf 0 f := by
  change (mapDomain negEx f).coeff (negEx 0) = f.coeff 0
  rw [coeff_mapDomain, Finsupp.mapDomain_apply (show Function.Injective negEx from neg_injective)]

/-- Cyclic permutation and sign reversal of the exponents identify the six
neighboring coefficients of the moment polynomial. -/
lemma a_moment_weight (n : ℕ) : cf 0 (S*T^n) = 6 * OMA.S_oeis_a228514.a n := by
  have hRot : rot T = T := by
    simp only [T,S,P₁,P₂,P₃,map_add,rot_mon,map_ofNat]
    ring
  have hInv : invPol T = T := by
    simp only [T,S,P₁,P₂,P₃,map_add,inv_mon,map_ofNat,neg_zero,neg_neg]
    norm_num
    ring
  have hR (a b c : ℤ) : cf 0 (mon c a b * T^n) = cf 0 (mon a b c * T^n) := by
    change cf (0,0,0) _ = cf (0,0,0) _
    simpa only [map_mul, rot_mon, map_pow, hRot] using cf_rot 0 0 0 (mon a b c * T^n)
  have hN (a b c : ℤ) : cf 0 (mon (-a) (-b) (-c) * T^n) = cf 0 (mon a b c * T^n) := by
    simpa only [map_mul, inv_mon, map_pow, hInv] using cf_inv (mon a b c * T^n)
  have h1 := hR 0 1 (-1)
  have h2 := hR (-1) 0 1
  have h3 := hN 0 1 (-1)
  have h4 := hN (-1) 0 1
  have h5 := hN 1 (-1) 0
  norm_num only [neg_zero, neg_neg] at h3 h4 h5
  simp only [S,P₁,P₂,P₃,add_mul,map_add,h1,h2,h3,h4,h5]
  change cf 0 (V'*T^n) + cf 0 (V'*T^n) + (cf 0 (V'*T^n) + cf 0 (V'*T^n)) +
    (cf 0 (V'*T^n) + cf 0 (V'*T^n)) = _
  rw [a_moment]
  ring

lemma M_dvd (p k e : ℕ) (hp : p.Prime) (hk : k < p)
    (hd : p^e ∣ (3*k).factorial) : p^e ∣ M k := by
  have hc := (hp.coprime_iff_not_dvd.mpr (fun h => (hp.dvd_factorial.mp h).not_gt hk))
  apply (hc.pow  e 3).dvd_of_dvd_mul_left
  rwa [M_spec]

lemma M_dvd_one (p k : ℕ) (hp : p.Prime) (hk : k < p) (h : p ≤ 3*k) :
    (p:ℤ) ∣ (M k:ℤ) := by
  exact_mod_cast (show p ∣ M k by simpa using M_dvd p k 1 hp hk (by simpa using hp.dvd_factorial.mpr h))

lemma M_dvd_two (p k : ℕ) (hp : p.Prime) (hk : k < p) (h : 2*p ≤ 3*k) :
    (p:ℤ)^2 ∣ (M k:ℤ) := by
  exact_mod_cast (M_dvd p k 2 hp hk <| by
    calc
      p^2 ∣ p.factorial * p.factorial := by
        rw [pow_two]
        exact Nat.mul_dvd_mul (hp.dvd_factorial.mpr le_rfl) (hp.dvd_factorial.mpr le_rfl)
      _ ∣ (p+p).factorial := Nat.factorial_mul_factorial_dvd_factorial_add p p
      _ ∣ (3*k).factorial := Nat.factorial_dvd_factorial (by omega))

lemma b_dvd (p n : ℕ) (hp : p.Prime) (hn : p ≤ n) (hn' : n < 2*p) :
    (p:ℤ) ∣ b n := by
  rw [b_eq_sum]
  apply dvd_sum
  intro k hk
  have hk' : k < n/2+1 := mem_range.mp hk
  by_cases h : n ≤ 3*k
  · rw [d, if_pos (by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (M_dvd_one p k hp (by omega) (by omega)) _) _
  · simp [d, show 2*k ≤ n by omega, Nat.choose_eq_zero_of_lt (show k < n-2*k by omega)]

lemma b_prev_dvd (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) :
    (p:ℤ) ∣ b (p-1) := by
  rw [b_eq_sum]
  apply dvd_sum
  intro k hk
  have hk' : k < (p-1)/2+1 := mem_range.mp hk
  by_cases h : p-1 ≤ 3*k
  · rw [d, if_pos (by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (M_dvd_one p k hp (by omega) (by omega)) _) _
  · simp [d, show 2*k ≤ p-1 by omega, Nat.choose_eq_zero_of_lt (show k < (p-1)-2*k by omega)]

lemma b_last_dvd (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    (p:ℤ)^2 ∣ b (2*p-1) := by
  rw [b_eq_sum]
  apply dvd_sum
  intro k hk
  have hk' : k < (2*p-1)/2+1 := mem_range.mp hk
  by_cases h : 2*p-1 ≤ 3*k
  · rw [d, if_pos (by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (M_dvd_two p k hp (by omega) (by omega)) _) _
  · simp [d, show 2*k ≤ 2*p-1 by omega, Nat.choose_eq_zero_of_lt (show k < (2*p-1)-2*k by omega)]

lemma b_prev_ne_zero (p : ℕ) (hp : p.Prime) (hlarge : 3 < p) (hmod : p % 3 = 1) :
    (b (p-1) : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let r := (p-1)/3
  have hr : 3*r = p-1 := by dsimp [r]; omega
  rw [b_eq_sum, Int.cast_sum, sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · simp only [d, if_pos (show 2*r ≤ p-1 by omega), show p-1-2*r = r by omega,
      Nat.choose_self, Nat.cast_one, one_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat]
    apply mul_ne_zero
    · intro h
      have hm : p ∣ M r := (ZMod.natCast_eq_zero_iff (M r) p).mp h
      have hf : p ∣ (3*r).factorial := M_spec r ▸ dvd_mul_of_dvd_right hm _
      have := hp.dvd_factorial.mp hf
      omega
    · apply pow_ne_zero
      change ((2:ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => (Nat.le_of_dvd (by decide) h).not_gt (by omega)
  · intro k hk hkr
    have hk' : k < (p-1)/2+1 := mem_range.mp hk
    by_cases h : p-1 ≤ 3*k
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      rw [d, if_pos (by omega)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (M_dvd_one p k hp (by omega) (by omega)) _) _
    · simp [d, show 2*k ≤ p-1 by omega, Nat.choose_eq_zero_of_lt (show k < (p-1)-2*k by omega)]

open Matrix

def H (n : ℕ) (w t : Pol) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => cf 0 (w * t^((i:ℕ)+(j:ℕ)))

def pascal (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((i:ℕ).choose j : ℤ) * 3^((i:ℕ)-j)

lemma pascal_det (n : ℕ) : (pascal n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [pascal]
  · intro i j hij
    simp [pascal, Nat.choose_eq_zero_of_lt (show (i:ℕ) < j from hij)]

lemma expand_T (n : ℕ) (i : Fin n) :
    T^(i:ℕ) = ∑ k : Fin n, (((i:ℕ).choose k * 3^((i:ℕ)-k) : ℕ) : Pol) * S^(k:ℕ) := by
  unfold T
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun k => (((i:ℕ).choose k * 3^((i:ℕ)-k) : ℕ) : Pol) * S^k)]
  trans ∑ k ∈ range ((i:ℕ)+1), (((i:ℕ).choose k * 3^((i:ℕ)-k) : ℕ) : Pol) * S^k
  · apply sum_congr rfl
    intro k _
    push_cast
    ring
  · apply sum_subset (range_mono i.isLt)
    intro k hk hk'
    simp [Nat.choose_eq_zero_of_lt (show (i:ℕ) < k by simpa using hk')]

/-- The Pascal matrix implements translation of the monomial basis. -/
lemma H_shift (n : ℕ) (w : Pol) : (H n w T).det = (H n w S).det := by
  have he : H n w T = pascal n * H n w S * (pascal n)ᵀ := by
    ext i j
    change cf 0 (w*T^((i:ℕ)+(j:ℕ))) = _
    rw [pow_add, expand_T n i, expand_T n j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_sum, sum_mul, map_sum]
    apply sum_congr rfl
    intro l hl
    apply sum_congr rfl
    intro k hk
    rw [show w * ((↑((i:ℕ).choose k * 3^((i:ℕ)-k)) * S^(k:ℕ)) *
        (↑((j:ℕ).choose l * 3^((j:ℕ)-l)) * S^(l:ℕ))) =
        (↑((i:ℕ).choose k * 3^((i:ℕ)-k)) : Pol) *
          ((↑((j:ℕ).choose l * 3^((j:ℕ)-l)) : Pol) * (w * S^((k:ℕ)+(l:ℕ)))) by rw [pow_add]; ring,
      cf_smul, cf_smul]
    simp only [pascal, H, Matrix.of_apply, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, pascal_det, one_mul, mul_one]

lemma H_A (p : ℕ) : (H p S S).det = 6^p * OMA.S_oeis_a228514.detA p := by
  rw [← H_shift]
  have he : H p S T = (6:ℤ) • (Matrix.of fun i j : Fin p => OMA.S_oeis_a228514.a ((i:ℕ)+(j:ℕ))) := by
    ext i j
    exact a_moment_weight _
  rw [he, Matrix.det_smul, Fintype.card_fin]
  rfl

lemma H_B (p : ℕ) : (H (p-1) (S*T^2) S).det = 6^(p-1) * OMA.S_oeis_a228514.detB p := by
  rw [← H_shift]
  have he : H (p-1) (S*T^2) T = (6:ℤ) •
      (Matrix.of fun i j : Fin (p-1) => OMA.S_oeis_a228514.a (((i:ℕ)+1)+((j:ℕ)+1))) := by
    ext i j
    change cf 0 (S*T^2*T^((i:ℕ)+(j:ℕ))) = 6 * OMA.S_oeis_a228514.a _
    rw [mul_assoc, ← pow_add, show 2+((i:ℕ)+(j:ℕ)) = ((i:ℕ)+1)+((j:ℕ)+1) by omega, a_moment_weight]
  rw [he, Matrix.det_smul, Fintype.card_fin]
  rfl

lemma HA_entry (n : ℕ) (i j : Fin n) : H n S S i j = b ((i:ℕ)+(j:ℕ)+1) := by
  change cf 0 (S*S^((i:ℕ)+(j:ℕ))) = cf 0 (S^((i:ℕ)+(j:ℕ)+1))
  rw [pow_succ']

lemma HB_entry (n : ℕ) (i j : Fin n) :
    H n (S*T^2) S i j =
      b ((i:ℕ)+(j:ℕ)+3) + 6*b ((i:ℕ)+(j:ℕ)+2) + 9*b ((i:ℕ)+(j:ℕ)+1) := by
  change cf 0 (S*T^2*S^((i:ℕ)+(j:ℕ))) = _
  unfold T b
  have e : S*(S+3)^2*S^((i:ℕ)+(j:ℕ)) =
      S^((i:ℕ)+(j:ℕ)+3) + (6:Pol)*S^((i:ℕ)+(j:ℕ)+2) +
      (9:Pol)*S^((i:ℕ)+(j:ℕ)+1) := by
    simp only [pow_add]
    ring
  rw [e, map_add, map_add, show (6:Pol) = ((6:ℕ):Pol) by norm_num, cf_smul,
    show (9:Pol) = ((9:ℕ):Pol) by norm_num, cf_smul]
  norm_num

lemma sq_dvd_prod {n : ℕ} (f : Fin n → ℤ) (p : ℤ) (i j : Fin n) (hij : i ≠ j)
    (hi : p ∣ f i) (hj : p ∣ f j) : p^2 ∣ ∏ l, f l := by
  rw [← prod_erase_mul univ f (mem_univ i), pow_two]
  exact mul_dvd_mul (hj.trans (dvd_prod_of_mem f (mem_erase.mpr ⟨hij.symm,mem_univ _⟩))) hi

lemma HA_dvd (p : ℕ) (hp : p.Prime) (hlarge : 3 < p) :
    (p:ℤ)^2 ∣ (H p S S).det := by
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hnd : ¬3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
    omega
  let i : Fin p := ⟨p-1, by omega⟩
  have hi (j : Fin p) : (p:ℤ) ∣ H p S S i j := by
    rw [HA_entry]
    exact b_dvd p _ hp (by dsimp [i]; omega) (by have := j.isLt; dsimp [i]; omega)
  have hi' (j : Fin p) : (p:ℤ) ∣ H p S S j i := by
    rw [HA_entry, add_comm (j:ℕ)]
    exact b_dvd p _ hp (by dsimp [i]; omega) (by have := j.isLt; dsimp [i]; omega)
  rw [Matrix.det_apply]
  apply dvd_sum
  intro σ hσ
  apply dvd_mul_of_dvd_right
  rcases hmod with hmod | hmod
  -- The last row and column give separate factors unless they meet at the corner.
  · by_cases hs : σ i = i
    · apply dvd_trans _ (dvd_prod_of_mem (fun k => H p S S (σ k) k) (mem_univ i))
      rw [hs, HA_entry, show (i:ℕ)+(i:ℕ)+1 = 2*p-1 by dsimp [i]; omega]
      exact b_last_dvd p hp hmod
    · refine sq_dvd_prod _ _ i (σ.symm i) ?_ (hi' (σ i)) ?_
      · intro he
        apply hs
        simpa using congrArg σ he
      · simpa using hi (σ.symm i)
  -- In this residue class the next-to-last row also consists of multiples of p.
  · let j : Fin p := ⟨p-2, by omega⟩
    have hij : i ≠ j := by
      intro he
      have := congrArg Fin.val he
      dsimp [i,j] at this
      omega
    refine sq_dvd_prod _ _ i j hij (hi' (σ i)) ?_
    rw [HA_entry]
    have hv := (σ j).isLt
    by_cases h : (σ j:ℕ)+j+1 = p-1
    · rw [h]
      exact b_prev_dvd p hp hmod
    · exact b_dvd p _ hp (by dsimp [j] at h ⊢; omega) (by dsimp [j]; omega)

lemma cancel_six (p n : ℕ) (hp : p.Prime) (hlarge : 3 < p) (z : ℤ)
    (h : (p:ℤ)^2 ∣ 6^n * z) : (p:ℤ)^2 ∣ z := by
  have h' : p^2 ∣ 6^n * z.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
  have hn : ¬p ∣ 6 := by
    rw [show 6 = 2*3 by decide, hp.dvd_mul]
    exact fun h => h.elim (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
      (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have hc := (hp.coprime_iff_not_dvd.mpr hn).pow 2 n
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hc.dvd_of_dvd_mul_left h')

lemma zmod_six_ne_zero (p : ℕ) (hp : p.Prime) (hlarge : 3 < p) : (6 : ZMod p) ≠ 0 := by
  change ((6:ℕ):ZMod p) ≠ 0
  rw [ne_eq, ZMod.natCast_eq_zero_iff, show 6 = 2*3 by decide, hp.dvd_mul]
  exact fun h => h.elim (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)

lemma sign_rev (n : ℕ) (hn : Even n) : Equiv.Perm.sign (@Fin.revPerm n) = (-1)^(n/2) := by
  have hz : Fintype.card (Function.fixedPoints (@Fin.revPerm n)) = 0 := by
    have : IsEmpty (Function.fixedPoints (@Fin.revPerm n)) := by
      constructor
      intro ⟨i, hi⟩
      have he : i.rev = i := hi
      have he' := congrArg Fin.val he
      rw [Fin.val_rev] at he'
      obtain ⟨k,hk⟩ := hn
      have := i.isLt
      omega
    exact Fintype.card_eq_zero
  rw [Equiv.Perm.sign_of_pow_two_eq_one, Fintype.card_fin, hz, Nat.sub_zero]
  ext i
  simp [pow_two, Equiv.Perm.mul_apply]

/-- Reversing the columns makes the shifted moment matrix upper triangular modulo p. -/
lemma B_zmod (p : ℕ) (hp : p.Prime) (hlarge : 3 < p) :
    (OMA.S_oeis_a228514.detB p : ZMod p) =
      (-1)^((p-1)/2) * (9 * (b (p-1) : ZMod p))^(p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  let f : ℤ →+* ZMod p := Int.castRingHom _
  let K := (H (p-1) (S*T^2) S).map f
  let J := K.submatrix id Fin.revPerm
  have hzero (m : ℕ) (h₁ : p ≤ m) (h₂ : m < 2*p) : (b m : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (b_dvd p m hp h₁ h₂)
  have hJ : J.IsUpperTriangular := by
    intro i j hij
    change (↑(H _ _ _ i j.rev) : ZMod p) = 0
    rw [HB_entry]
    have hrev := Fin.val_rev j
    have hii := i.isLt
    have hjj := j.isLt
    have hij' : (j:ℕ) < i := hij
    push_cast
    rw [hzero _ (by omega) (by omega), hzero _ (by omega) (by omega), hzero _ (by omega) (by omega)]
    ring
  have hdiag (i : Fin (p-1)) : J i i = 9 * (b (p-1) : ZMod p) := by
    change (↑(H _ _ _ i i.rev) : ZMod p) = _
    rw [HB_entry]
    have hrev := Fin.val_rev i
    have hii := i.isLt
    push_cast
    rw [hzero _ (by omega) (by omega), hzero _ (by omega) (by omega),
      show (i:ℕ)+(i.rev:ℕ)+1 = p-1 by omega]
    ring
  have heven : Even (p-1) := by
    have ho := hp.odd_of_ne_two (by omega)
    exact Nat.even_sub (by omega) |>.mpr (by simp [ho])
  have hdetJ : J.det = (9 * (b (p-1) : ZMod p))^(p-1) := by
    rw [Matrix.det_of_isUpperTriangular hJ]
    simp [hdiag]
  have hK : K.det = ((6:ZMod p)^(p-1)) * (OMA.S_oeis_a228514.detB p : ZMod p) := by
    change (f.mapMatrix (H _ _ _)).det = _
    rw [← f.map_det, H_B, map_mul, map_pow, map_ofNat]
    rfl
  rw [ZMod.pow_card_sub_one_eq_one (zmod_six_ne_zero p hp hlarge), one_mul] at hK
  have hperm : J.det = ((-1 : ZMod p)^((p-1)/2)) * K.det := by
    unfold J
    rw [Matrix.det_permute', sign_rev _ heven]
    simp
  have hs : ((-1 : ZMod p)^((p-1)/2)) * ((-1 : ZMod p)^((p-1)/2)) = 1 := by
    rw [← mul_pow]
    simp
  rw [← hK, ← hdetJ, hperm, ← mul_assoc, hs, one_mul]

end

end Proof_S_oeis_a228514


open Proof_S_oeis_a228514 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228514.main := by
  intro p hp hlarge
  have hA := HA_dvd p hp hlarge
  rw [H_A] at hA
  refine ⟨cancel_six p p hp hlarge _ hA, ?_, ?_⟩
  · intro hmod
    let : Fact p.Prime := ⟨hp⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    rw [B_zmod p hp hlarge, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ZMod.pow_card_sub_one_eq_one, mul_one]
    apply mul_ne_zero _ (b_prev_ne_zero p hp hlarge hmod)
    change ((9:ℕ):ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff, show 9 = 3*3 by decide, hp.dvd_mul, or_self]
    exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  · intro hmod
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [B_zmod p hp hlarge, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (b_prev_dvd p hp hmod), mul_zero,
      zero_pow (by omega), mul_zero]
