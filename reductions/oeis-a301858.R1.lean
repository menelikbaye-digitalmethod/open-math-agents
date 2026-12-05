import OMAStatements.S_oeis_a301858


/-! Zhi-Wei Sun conjectured that precisely 1, 5, 29 and 65 are sums of
two squares without a representation by x²+y²+2z² with nonzero z.
A four-square identity settles every square greater than one. Parity and
reduction modulo three restrict every remaining exception to 5 modulo 12.
For these odd inputs, a change of variables gives an equivalent question
about representing twice the input by three nonzero squares.

Source: https://oeis.org/A301858 . Formalization: @Venkat-RJ. -/

namespace OMA.R_oeis_a301858_R1
open OMA.S_oeis_a301858
private def Represented (n : ℤ) : Prop :=
  ∃ x y z : ℤ, z ≠ 0 ∧ n = x^2+y^2+2*z^2

/-- A four-square identity supplies a ternary representation whenever its
third coordinate is nonzero. -/
private theorem zero_component {n : ℤ} (h : ¬ Represented n) (a b c d : ℤ)
    (he : n = (a^2+b^2+c^2+d^2)^2) : b*d-a*c+c*d+a*b = 0 := by
  by_contra ne
  exact h ⟨a^2-d^2+2*b*c, b^2-c^2-2*a*d, _, ne, by rw [he]; ring⟩

/-- Averaging over the four sign choices isolates a product of coordinates. -/
private theorem zero_product {n : ℤ} (h : ¬ Represented n) (a b c d : ℤ)
    (he : n = (a^2+b^2+c^2+d^2)^2) : a*b = 0 := by
  have h₁ := zero_component h a b c d he
  have h₂ := zero_component h a b (-c) d (by simpa using he)
  have h₃ := zero_component h a b c (-d) (by simpa using he)
  have h₄ := zero_component h a b (-c) (-d) (by simpa using he)
  linarith only [h₁,h₂,h₃,h₄]

/-- If no representation existed, every pair of coordinates in a four-square
representation of the prime would have product zero. Their sum would square
to the prime itself. -/
private theorem prime_square {p : ℕ} (hp : p.Prime) : Represented ((p : ℤ)^2) := by
  obtain ⟨a,b,c,d,he⟩ := hp.sum_four_squares
  by_contra h
  have pair (w x y z : ℕ) (hs : w^2+x^2+y^2+z^2 = p) : w*x = 0 := by
    have hs' : (w:ℤ)^2+(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 = p := by exact_mod_cast hs
    exact_mod_cast zero_product h w x y z (congrArg (fun t : ℤ => t^2) hs'.symm)
  have hab := pair a b c d he
  have hac := pair a c b d (by omega)
  have had := pair a d c b (by omega)
  have hbc := pair b c a d (by omega)
  have hbd := pair b d a c (by omega)
  have hcd := pair c d a b (by omega)
  exact (Nat.prime_iff.mp hp).not_isSquare
    ⟨a+b+c+d, by nlinarith only [he,hab,hac,had,hbc,hbd,hcd]⟩

theorem square_rep {m : ℕ} (hm : 1 < m) : Represented ((m : ℤ)^2) := by
  obtain ⟨p,hp,c,hc⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hc0 : (c:ℤ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by rintro rfl; simp_all)
  obtain ⟨x,y,z,hz,he⟩ := prime_square hp
  refine ⟨c*x,c*y,c*z,mul_ne_zero hc0 hz,?_⟩
  rw [hc, Nat.cast_mul, mul_pow, he]
  ring


private theorem by_two {u v : ℤ} (hu : u ≠ 0) (h : u%2 = v%2) : Represented (u^2+v^2) := by
  let a := (u+v)/2
  let b := (u-v)/2
  have hab : u = a+b := by dsimp [a,b]; omega
  have hba : v = a-b := by dsimp [a,b]; omega
  by_cases ha : a = 0
  · exact ⟨a,a,b,by omega,by rw [hab,hba]; ring⟩
  · exact ⟨b,b,a,ha,by rw [hab,hba]; ring⟩

private theorem by_three {u v : ℤ} (hu : u ≠ 0) (h : u%3 = 0) : Represented (u^2+v^2) := by
  let a := u/3
  have he : u = 3*a := by dsimp [a]; omega
  exact ⟨a,v,2*a,by omega,by rw [he]; ring⟩

private theorem square_nat {n : ℕ} (w : ℤ) (h : (n:ℤ) = w^2) : IsSquare n := by
  refine ⟨w.natAbs,?_⟩
  have he : (n:ℤ) = (w.natAbs:ℤ)^2 := h.trans (Int.natAbs_pow_two w).symm
  simpa [pow_two] using (show n = w.natAbs^2 by exact_mod_cast he)

theorem residue {n : ℕ} (h : T n) (hns : ¬ IsSquare n) : n % 12 = 5 := by
  obtain ⟨_,⟨u,v,he⟩,hr⟩ := h
  have hu : u ≠ 0 := by rintro rfl; exact hns (square_nat v (by simpa using he))
  have hv : v ≠ 0 := by rintro rfl; exact hns (square_nat u (by simpa using he))
  have par : u%2 ≠ v%2 := fun hpar => hr (he ▸ by_two hu hpar)
  have h3u : u%3 ≠ 0 := fun hd => hr (he ▸ by_three hu hd)
  have h3v : v%3 ≠ 0 := by
    intro hd
    apply hr
    rw [he,add_comm]
    exact by_three hv hd
  have ou : 0 ≤ u % 12 ∧ u %12 < 12 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have ov : 0 ≤ v % 12 ∧ v %12 < 12 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have finite : ∀ i j : Fin 12, i.val%2 ≠ j.val%2 → i.val%3 ≠ 0 → j.val%3 ≠ 0 →
      (i.val^2+j.val^2)%12 = 5 := by decide +kernel
  obtain ⟨i,hi⟩ : ∃ i : ℕ, u%12 = (i:ℤ) := ⟨(u%12).toNat,(Int.toNat_of_nonneg ou.1).symm⟩
  obtain ⟨j,hj⟩ : ∃ j : ℕ, v%12 = (j:ℤ) := ⟨(v%12).toNat,(Int.toNat_of_nonneg ov.1).symm⟩
  have f := finite ⟨i,by omega⟩ ⟨j,by omega⟩ (by change i%2 ≠ j%2; omega)
    (by change i%3 ≠ 0; omega) (by change j%3 ≠ 0; omega)
  change (i^2+j^2)%12 = 5 at f
  have eqmod : (n:ℤ) % 12 = ((i:ℤ)^2+(j:ℤ)^2)%12 := by
    have h₁ : u ≡ (i:ℤ) [ZMOD 12] := by change u%12 = (i:ℤ)%12; omega
    have h₂ : v ≡ (j:ℤ) [ZMOD 12] := by change v%12 = (j:ℤ)%12; omega
    rw [he]
    exact (h₁.pow 2).add (h₂.pow 2)
  have : (n:ℤ)%12 = 5 := eqmod.trans (by exact_mod_cast f)
  exact_mod_cast this


private theorem abs_bound {a : ℕ} (h : a^2 ≤ 65) : a < 9 := by
  by_contra! hi
  have := Nat.pow_le_pow_left hi 2
  omega

private theorem no_small_triple : ∀ x y z : Fin 9, z.val ≠ 0 →
    x.val^2 + y.val^2 + 2*z.val^2 ∉ ({1,5,29,65} : Set ℕ) := by decide +kernel

theorem listed {n : ℕ} (hn : n ∈ ({1,5,29,65} : Set ℕ)) : T n := by
  have cases := hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at cases
  have bound : n ≤ 65 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rcases cases with rfl | rfl | rfl | rfl
    · exact ⟨1, 0, by norm_num⟩
    · exact ⟨2, 1, by norm_num⟩
    · exact ⟨5, 2, by norm_num⟩
    · exact ⟨8, 1, by norm_num⟩
  · rintro ⟨x,y,z,hz,eq⟩
    rw [← Int.natAbs_pow_two x, ← Int.natAbs_pow_two y, ← Int.natAbs_pow_two z] at eq
    have e : n = x.natAbs^2 + y.natAbs^2 + 2*z.natAbs^2 := by exact_mod_cast eq
    exact no_small_triple ⟨x.natAbs, abs_bound (by omega)⟩ ⟨y.natAbs, abs_bound (by omega)⟩
      ⟨z.natAbs, abs_bound (by omega)⟩ (Int.natAbs_ne_zero.mpr hz) (e ▸ hn)

private theorem square_case {n : ℕ} (ht : T n) (hs : IsSquare n) : n = 1 := by
  obtain ⟨m,hm⟩ := hs
  have he : n = m^2 := by simpa [pow_two] using hm
  by_cases small : m ≤ 1
  · have hn := ht.1
    interval_cases m <;> simp_all
  · apply False.elim <| ht.2.2 ?_
    rw [he,Nat.cast_pow]
    exact square_rep (by omega)

private theorem small_case {n : ℕ} (ht : T n) (hm : n%12 = 5) (hn : n ≤ 65) :
    n ∈ ({1,5,29,65} : Set ℕ) := by
  have cases : n=5 ∨ n=17 ∨ n=29 ∨ n=41 ∨ n=53 ∨ n=65 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · exact False.elim (ht.2.2 ⟨0,3,2,by decide,by decide⟩)
  · simp
  · exact False.elim (ht.2.2 ⟨0,3,4,by decide,by decide⟩)
  · exact False.elim (ht.2.2 ⟨3,6,2,by decide,by decide⟩)
  · simp


private def ThreeNonzero (n : ℕ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ (n : ℤ) = a^2 + b^2 + c^2

private theorem sq_mod_four (x : ℤ) : x^2 % 4 = x % 2 := by
  obtain ⟨t,rfl | rfl⟩ := Int.even_or_odd' x
  · have e : (2*t)^2 = 4*t^2 := by ring
    omega
  · have e : (2*t+1)^2 = 4*(t^2+t)+1 := by ring
    omega

private theorem rotate_pair {n : ℕ} {u v w : ℤ} (hu : u%2=1) (hv : v%2=1)
    (hw : w%2=0) (nz : w ≠ 0) (eq : 2*(n : ℤ) = u^2+v^2+w^2) :
    ∃ x y z : ℤ, z ≠ 0 ∧ (n : ℤ) = x^2+y^2+2*z^2 := by
  have add : 2*((u+v)/2) = u+v := by omega
  have sub : 2*((u-v)/2) = u-v := by omega
  have ew : 2*(w/2) = w := by omega
  refine ⟨(u+v)/2, (u-v)/2, w/2, by omega, ?_⟩
  nlinarith only [eq, congrArg (fun t : ℤ => t^2) add,
    congrArg (fun t : ℤ => t^2) sub, congrArg (fun t : ℤ => t^2) ew]

theorem represented_iff_three_nonzero {n : ℕ} (odd : Odd n) :
    (∃ x y z : ℤ, z ≠ 0 ∧ (n : ℤ) = x^2 + y^2 + 2*z^2) ↔ ThreeNonzero (2*n) := by
  obtain ⟨t,ht⟩ := odd
  have odd' : (n : ℤ) = 2*(t : ℤ)+1 := by exact_mod_cast ht
  constructor
  · rintro ⟨x,y,z,hz,eq⟩
    have plus : x+y ≠ 0 := by
      intro bad
      have e : x = -y := by omega
      have hn : (n : ℤ) = 2*(y^2+z^2) := by rw [e] at eq; nlinarith only [eq]
      omega
    have minus : x-y ≠ 0 := by
      intro bad
      have e : x = y := by omega
      have hn : (n : ℤ) = 2*(y^2+z^2) := by rw [e] at eq; nlinarith only [eq]
      omega
    refine ⟨x+y,x-y,2*z,plus,minus,by omega,?_⟩
    push_cast
    nlinarith only [eq]
  · rintro ⟨a,b,c,ha,hb,hc,eq⟩
    push_cast at eq
    have sa := sq_mod_four a
    have sb := sq_mod_four b
    have sc := sq_mod_four c
    have parity : a%2+b%2+c%2 = 2 := by omega
    by_cases even : c%2=0
    · exact rotate_pair (by omega) (by omega) even hc eq
    · by_cases even' : b%2=0
      · exact rotate_pair (u:=a) (v:=c) (by omega) (by omega) even' hb (by linarith only [eq])
      · exact rotate_pair (u:=b) (v:=c) (w:=a) (by omega) (by omega) (by omega) ha (by linarith only [eq])

/-- Represent twice each remaining prime by three nonzero squares. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 65 < p → p%12 = 5 →
    (∃ u v : ℤ, (p:ℤ) = u^2+v^2) →
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ (2*(p:ℤ)) = a^2+b^2+c^2

/-- Represent twice each remaining composite nonsquare by three nonzero squares. -/
def H2 : Prop := ∀ n : ℕ, ¬ n.Prime → ¬ IsSquare n → 65 < n → n%12 = 5 →
    (∃ u v : ℤ, (n:ℤ) = u^2+v^2) →
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ (2*(n:ℤ)) = a^2+b^2+c^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301858.main := by
  intro h1 h2
  ext n
  constructor
  · intro (ht : T n)
    by_cases hs : IsSquare n
    · simp [square_case ht hs]
    have hm := residue ht hs
    by_cases small : n ≤ 65
    · exact small_case ht hm small
    apply False.elim <| ht.2.2 ?_
    apply (represented_iff_three_nonzero (by rw [Nat.odd_iff]; omega : Odd n)).mpr
    by_cases hp : n.Prime
    · exact h1 n hp (by omega) hm ht.2.1
    · exact h2 n hp hs (by omega) hm ht.2.1
  · exact listed

theorem converse (h : type_of% @OMA.S_oeis_a301858.main) : H1 ∧ H2 := by
  have aux {n : ℕ} (hn : 65 < n) (hs : ∃ u v : ℤ, (n:ℤ) = u^2+v^2) :
      Represented n := by
    by_contra bad
    have ht : n ∈ {m : ℕ | T m} := ⟨by omega,hs,bad⟩
    rw [h] at ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    omega
  have ternary {n : ℕ} (hn : 65 < n) (hm : n%12 = 5) (hs : ∃ u v : ℤ, (n:ℤ) = u^2+v^2) :
      ThreeNonzero (2*n) := (represented_iff_three_nonzero (by rw [Nat.odd_iff]; omega : Odd n)).mp (aux hn hs)
  exact ⟨fun _ _ hn hm hs => ternary hn hm hs,fun _ _ _ hn hm hs => ternary hn hm hs⟩

end OMA.R_oeis_a301858_R1
