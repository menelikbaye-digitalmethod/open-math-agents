import OMAStatements.S_mo_266659

/-!
MathOverflow 266659: the assumption "`pq = 0` iff `qp = 0`" for idempotents forces every idempotent
`e` to be central (apply it to `1 - e` and the idempotent `e + e x (1 - e)`). Then `p ∧ q = pq`
and both sides of the inequality equal `pq + ef`.
-/

namespace OMA.P266659

open OMA.S_mo_266659

variable {R : Type} [Ring R]

lemma b
    (d : ∀ p q : R, IsIdempotentElem p → IsIdempotentElem q → (p * q = 0 ↔ q * p = 0))
    {e : R} (he : IsIdempotentElem e) (x : R) : e * x * (1 - e) = 0 := by
  have he' : e * e = e := he
  set y := e * x * (1 - e) with hy
  have n : e * y = y := by grind
  have s : y * e = 0 := by
    rw [hy, show e * x * (1 - e) * e = e * x * (e - e * e) by noncomm_ring, he', sub_self,
      mul_zero]
  have z : y * y = 0 := by
    rw [show y * y = y * (e * y) by rw [n], ← mul_assoc, s, zero_mul]
  have hq : IsIdempotentElem (e + y) := by
    show (e + y) * (e + y) = e + y
    rw [show (e + y) * (e + y) = e * e + e * y + y * e + y * y by noncomm_ring, he', n, s,
      z]
    abel
  have h0 : (1 - e) * (e + y) = 0 := by
    rw [show (1 - e) * (e + y) = e + y - e * e - e * y by noncomm_ring, he', n]; abel
  have h1 := (d _ _ he.one_sub hq).1 h0
  rw [show (e + y) * (1 - e) = e + y - e * e - y * e by noncomm_ring, he', s] at h1
  simpa using h1

lemma i
    (d : ∀ p q : R, IsIdempotentElem p → IsIdempotentElem q → (p * q = 0 ↔ q * p = 0))
    {e : R} (he : IsIdempotentElem e) (x : R) : e * x = x * e := by
  have h1 := b d he x
  have h2 := b d he.one_sub x
  rw [sub_sub_cancel] at h2
  have a1 : e * x = e * x * e := by
    rw [show e * x * (1 - e) = e * x - e * x * e by noncomm_ring] at h1
    exact sub_eq_zero.1 h1
  have a2 : x * e = e * x * e := by
    rw [show (1 - e) * x * e = x * e - e * x * e by noncomm_ring] at h2
    exact sub_eq_zero.1 h2
  rw [a1, a2]

lemma c {p q : R} (hp : p * p = p) (hq : q * q = q) (C : q * p = p * q) :
    p * q * (p * q) = p * q := by
  calc p * q * (p * q) = p * (q * p) * q := by noncomm_ring
    _ = p * (p * q) * q := by rw [C]
    _ = (p * p) * (q * q) := by noncomm_ring
    _ = p * q := by rw [hp, hq]

lemma g {inf : R → R → R}
    (h : ∀ p q : R, IsIdempotentElem p → IsIdempotentElem q →
        IsIdempotentElem (inf p q) ∧ IdemLE (inf p q) p ∧ IdemLE (inf p q) q ∧
          ∀ r : R, IsIdempotentElem r → IdemLE r p → IdemLE r q → IdemLE r (inf p q))
    (hc : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e)
    {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) : inf p q = p * q := by
  obtain ⟨-, ⟨J, -⟩, ⟨H, -⟩, u⟩ := h p q hp hq
  have hp' : p * p = p := hp
  have hq' : q * q = q := hq
  have k : IsIdempotentElem (p * q) := c hp' hq' (hc q hq p)
  have w : IdemLE (p * q) p := ⟨by rw [mul_assoc, ← hc p hp q, ← mul_assoc, hp'],
    by rw [← mul_assoc, hp']⟩
  have v : IdemLE (p * q) q := ⟨by rw [mul_assoc, hq'],
    by rw [← mul_assoc, hc q hq p, mul_assoc, hq']⟩
  obtain ⟨h1, -⟩ := u _ k w v
  -- `m * (p * q) = m` and `(p * q) * m = p * q`
  calc inf p q = inf p q * p * q := by rw [J, H]
    _ = inf p q * (p * q) := by rw [mul_assoc]
    _ = p * q * inf p q := (hc _ k _).symm
    _ = p * q := h1

end OMA.P266659

open OMA.P266659 OMA.S_mo_266659 in
theorem OMA.solution : type_of% @OMA.S_mo_266659.main := by
  intro R _ inf sup h _ d p q e f hp hq he hf j G D l
  have hc : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e :=
    fun e he x => i d he x
  have E : e * p = 0 := by rw [← hc p hp e, j]
  have F : f * q = 0 := by rw [← hc q hq f, l]
  have hp' : p * p = p := hp
  have he' : e * e = e := he
  have hq' : q * q = q := hq
  have hf' : f * f = f := hf
  have hpe' : IsIdempotentElem (p + e) := by
    show (p + e) * (p + e) = p + e
    rw [add_mul, mul_add, mul_add, hp', j, E, he']; abel
  have hqf' : IsIdempotentElem (q + f) := by
    show (q + f) * (q + f) = q + f
    rw [add_mul, mul_add, mul_add, hq', l, F, hf']; abel
  rw [g h hc hpe' hqf', g h hc hp hq, g h hc he hf]
  have I : e * q = 0 := by rw [← hc q hq e, D]
  have hx : (p + e) * (q + f) = p * q + e * f := by
    rw [add_mul, mul_add, mul_add, G, I]; abel
  rw [hx]
  have m : p * q * (e * f) = 0 := by grind
  have o : e * f * (p * q) = 0 := by grind
  have k : p * q * (p * q) = p * q := c hp' hq' (hc q hq p)
  have B : e * f * (e * f) = e * f := c he' hf' (hc f hf e)
  have t : (p * q + e * f) * (p * q + e * f) = p * q + e * f := by
    rw [add_mul, mul_add, mul_add, k, m, o, B]; abel
  exact ⟨t, t⟩
