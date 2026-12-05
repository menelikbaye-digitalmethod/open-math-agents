import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1

/-!
The unit-valuation case of the composite-cofactor reduction in PR 69061.
The first hypothesis forces the small primes in the support. In the other
three hypotheses those primes have been removed from the divisibility and
from both bounds on the product of successor ratios. The fixed factors 5+1
and 11+1 account for two powers of three. When the distinguished prime is 11,
its factor also cancels from the divisibility.

The successor-product framework comes from MacChan1203's odd-prime seed
reduction in PR 56537, following the component partition by drdedge and
the finite component search by NonEstSpes in PR 44930.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ (Q : Finset ℕ) (d N : ℕ),
    (∀ p∈Q, p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    d∈Q → d%3=2 → (d+1).factorization 3=1 →
    d*(∏ p∈Q,(p+1)) ∣ 2^N*81*(∏ p∈Q,p) →
    (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏ p∈Q, (((p:ℚ)+1)/p)) →
    (∏ p∈Q, (((p:ℚ)+1)/p)) < (243/128:ℚ) →
    ({5,7,11,13,19,31}:Finset ℕ) ⊆ Q ∧
      ((d=11 ∧ ∀ q∈Q\({5,7,11,13,19,31}:Finset ℕ), q=17 ∨ 32≤q) ∨
       (d∉({5,7,11,13,19,31}:Finset ℕ) ∧ 47≤d ∧ (37∈Q ∨ 43∈Q) ∧
        ∀ q∈Q\({5,7,11,13,19,31,37,43}:Finset ℕ), 47≤q))

def H2 : Prop :=
  ∀ (V : Finset ℕ) (N : ℕ),
    (∀p∈V,p.Prime ∧ (p=17 ∨ 32≤p) ∧ p∉({137,547}:Finset ℕ)) →
    (∏p∈V,(p+1)) ∣ 2^N*9*7657*(∏p∈V,p) →
    (2274129/2097152:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏p∈V,(((p:ℚ)+1)/p)) →
    (∏p∈V,(((p:ℚ)+1)/p)) < (2274129/2097152:ℚ) → False

def H3 : Prop :=
  ∀r:ℕ, r=37 ∨ r=43 →
  ∀ (V : Finset ℕ) (d N : ℕ),
    (∀p∈V,p.Prime ∧ 47≤p ∧ p∉({137,547}:Finset ℕ)) →
    d∈V → d%3=2 → (d+1).factorization 3=1 →
    d*(∏p∈V,(p+1)) ∣ 2^N*9*(84227*r/((r+1)/2^((r+1).factorization 2)))*(∏p∈V,p) →
    ((2274129/2097152:ℚ)*(r:ℚ)/((r:ℚ)+1))*((2^90:ℚ)/(2^90+1)) ≤ (∏p∈V,(((p:ℚ)+1)/p)) →
    (∏p∈V,(((p:ℚ)+1)/p)) < ((2274129/2097152:ℚ)*(r:ℚ)/((r:ℚ)+1)) → False

def H4 : Prop :=
  ∀ (V : Finset ℕ) (d N : ℕ),
    (∀p∈V,p.Prime ∧ 47≤p ∧ p∉({137,547}:Finset ℕ)) →
    d∈V → d%3=2 → (d+1).factorization 3=1 →
    d*(∏p∈V,(p+1)) ∣ 2^N*9*641173*(∏p∈V,p) →
    (17311671/16777216:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏p∈V,(((p:ℚ)+1)/p)) →
    (∏p∈V,(((p:ℚ)+1)/p)) < (17311671/16777216:ℚ) → False

section

private theorem splitProd {M : Type*} [CommMonoid M] {X Q : Finset ℕ}
    (hX : X ⊆ Q) (f : ℕ → M) :
    (∏ p ∈ Q, f p) = (∏ p ∈ X, f p) * (∏ p ∈ Q \ X, f p) := by
  rw [mul_comm, Finset.prod_sdiff hX]

theorem tail_dvd {Q X : Finset ℕ} {g K N d : ℕ}
    (hX : X⊆Q) (gpos : 0<g) (gdiv : g ∣ (∏ p ∈ X, (p+1)))
    (eq : 81*(∏ p ∈ X, p)=g*(9*K))
    (h : d*(∏ p ∈ Q, (p+1)) ∣ 2^N*81*(∏ p ∈ Q, p)) :
    d*(∏ p ∈ (Q\X), (p+1)) ∣ 2^N*9*K*(∏ p ∈ (Q\X), p) := by
  have hs : (∏ p ∈ Q, (p+1)) = (∏ p ∈ X, (p+1)) * (∏ p ∈ (Q\X), (p+1)) := splitProd hX (·+1)
  have hp : (∏ p ∈ Q, p) = (∏ p ∈ X, p) * (∏ p ∈ (Q\X), p) := splitProd hX id
  apply Nat.dvd_of_mul_dvd_mul_left gpos
  calc
    g*(d*(∏ p ∈ (Q\X), (p+1))) ∣ (∏ p ∈ X, (p+1))*(d*(∏ p ∈ (Q\X), (p+1))) :=
      Nat.mul_dvd_mul_right gdiv _
    _ = d*(∏ p ∈ Q, (p+1)) := by rw [hs]; ring
    _ ∣ 2^N*81*(∏ p ∈ Q, p) := h
    _ = 2^N*(81*(∏ p ∈ X, p))*(∏ p ∈ (Q\X), p) := by rw [hp]; ring
    _ = g*(2^N*9*K*(∏ p ∈ (Q\X), p)) := by rw [eq]; ring

theorem unmark_eleven {V : Finset ℕ} {N : ℕ} :
    (11*(∏ p ∈ V, (p+1)) ∣ 2^N*9*84227*(∏ p ∈ V, p)) ↔
      (∏ p ∈ V, (p+1)) ∣ 2^N*9*7657*(∏ p ∈ V, p) := by
  have eq : 2^N*9*84227*(∏ p ∈ V, p)=11*(2^N*9*7657*(∏ p ∈ V, p)) := by ring
  rw [eq]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide),Nat.mul_dvd_mul_left _⟩

theorem window_iff {Q X : Finset ℕ} {scale T : ℚ}
    (hX : X⊆Q) (hpos : 0<(∏ p ∈ X, (((p:ℚ)+1)/p))) (heq : (243/128:ℚ)=(∏ p ∈ X, (((p:ℚ)+1)/p))*T) :
    ((243/128:ℚ)*scale ≤ (∏ p ∈ Q, (((p:ℚ)+1)/p)) ∧ (∏ p ∈ Q, (((p:ℚ)+1)/p)) < 243/128) ↔
      (T*scale ≤ (∏ p ∈ (Q\X), (((p:ℚ)+1)/p)) ∧ (∏ p ∈ (Q\X), (((p:ℚ)+1)/p)) < T) := by
  have hw : (∏ p ∈ Q, (((p:ℚ)+1)/p)) = (∏ p ∈ X, (((p:ℚ)+1)/p)) * (∏ p ∈ (Q\X), (((p:ℚ)+1)/p)) := splitProd hX (fun p => ((p:ℚ)+1)/p)
  rw [hw,heq,mul_assoc,mul_le_mul_iff_right₀ hpos,mul_lt_mul_iff_right₀ hpos]

theorem tail_window {Q X : Finset ℕ} {scale T : ℚ}
    (hX : X⊆Q) (hpos : 0<(∏ p ∈ X, (((p:ℚ)+1)/p))) (heq : (243/128:ℚ)=(∏ p ∈ X, (((p:ℚ)+1)/p))*T)
    (lo : (243/128:ℚ)*scale ≤ (∏ p ∈ Q, (((p:ℚ)+1)/p))) (hi : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < 243/128) :
    T*scale ≤ (∏ p ∈ (Q\X), (((p:ℚ)+1)/p)) ∧ (∏ p ∈ (Q\X), (((p:ℚ)+1)/p)) < T :=
  (window_iff hX hpos heq).mp ⟨lo,hi⟩

theorem close_eleven (child : H2) {Q : Finset ℕ} {N : ℕ}
    (allowed : ∀p∈Q,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (head : ({5,7,11,13,19,31}:Finset ℕ)⊆Q) (lower : ∀p∈Q\({5,7,11,13,19,31}:Finset ℕ),(p=17 ∨ 32≤p))
    (div : 11*(∏p∈Q,(p+1)) ∣ 2^N*81*(∏p∈Q,p))
    (lo : (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏p∈Q,(((p:ℚ)+1)/p))) (hi : (∏p∈Q,(((p:ℚ)+1)/p)) < (243/128:ℚ)) : False := by
  let V := Q\({5,7,11,13,19,31}:Finset ℕ)
  have valid (p : ℕ) (hp : p∈V) : p.Prime ∧ (p=17 ∨ 32≤p) ∧ p∉({137,547}:Finset ℕ) := by
    obtain ⟨pp,_,ex⟩ := allowed p (mem_sdiff.mp hp).1
    exact ⟨pp,lower p hp,fun bad=>ex (mem_insert_of_mem bad)⟩
  have budget := tail_dvd (g:=315) (K:=84227) head (by decide)
    (by decide +kernel) (by decide +kernel) div
  obtain ⟨below,above⟩ := tail_window (T:=(2274129/2097152:ℚ)) head (by decide +kernel)
    (by decide +kernel) lo hi
  exact child V N valid (unmark_eleven.mp budget) below above

theorem close_only37 (child : H3) {Q : Finset ℕ} {d N : ℕ}
    (allowed : ∀p∈Q,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (head : ({5,7,11,13,19,31,37}:Finset ℕ)⊆Q) (lower : ∀p∈Q\({5,7,11,13,19,31,37}:Finset ℕ),47≤p)
    (hd : d∈Q\({5,7,11,13,19,31,37}:Finset ℕ)) (ch : d%3=2) (val : (d+1).factorization 3=1)
    (div : d*(∏p∈Q,(p+1)) ∣ 2^N*81*(∏p∈Q,p))
    (lo : (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏p∈Q,(((p:ℚ)+1)/p))) (hi : (∏p∈Q,(((p:ℚ)+1)/p)) < (243/128:ℚ)) : False := by
  let V := Q\({5,7,11,13,19,31,37}:Finset ℕ)
  have valid (p : ℕ) (hp : p∈V) : p.Prime ∧ 47≤p ∧ p∉({137,547}:Finset ℕ) := by
    obtain ⟨pp,_,ex⟩ := allowed p (mem_sdiff.mp hp).1
    exact ⟨pp,lower p hp,fun bad=>ex (mem_insert_of_mem bad)⟩
  have budget := tail_dvd (g:=5985) (K:=164021) head (by decide)
    (by decide +kernel) (by decide +kernel) div
  obtain ⟨below,above⟩ := tail_window (T:=(4428567/4194304:ℚ)) head (by decide +kernel)
    (by decide +kernel) lo hi
  have coef : (84227*37/((37+1)/2^((37+1:ℕ).factorization 2)))=164021 := by decide +kernel
  have target : ((2274129/2097152:ℚ)*((37:ℕ):ℚ)/(((37:ℕ):ℚ)+1))=(4428567/4194304:ℚ) := by norm_num
  have branch := (child 37 (by decide) V d N valid hd ch val)
  rw [coef,target] at branch
  exact branch budget below above

theorem close_only43 (child : H3) {Q : Finset ℕ} {d N : ℕ}
    (allowed : ∀p∈Q,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (head : ({5,7,11,13,19,31,43}:Finset ℕ)⊆Q) (lower : ∀p∈Q\({5,7,11,13,19,31,43}:Finset ℕ),47≤p)
    (hd : d∈Q\({5,7,11,13,19,31,43}:Finset ℕ)) (ch : d%3=2) (val : (d+1).factorization 3=1)
    (div : d*(∏p∈Q,(p+1)) ∣ 2^N*81*(∏p∈Q,p))
    (lo : (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏p∈Q,(((p:ℚ)+1)/p))) (hi : (∏p∈Q,(((p:ℚ)+1)/p)) < (243/128:ℚ)) : False := by
  let V := Q\({5,7,11,13,19,31,43}:Finset ℕ)
  have valid (p : ℕ) (hp : p∈V) : p.Prime ∧ 47≤p ∧ p∉({137,547}:Finset ℕ) := by
    obtain ⟨pp,_,ex⟩ := allowed p (mem_sdiff.mp hp).1
    exact ⟨pp,lower p hp,fun bad=>ex (mem_insert_of_mem bad)⟩
  have budget := tail_dvd (g:=3465) (K:=329251) head (by decide)
    (by decide +kernel) (by decide +kernel) div
  obtain ⟨below,above⟩ := tail_window (T:=(8889777/8388608:ℚ)) head (by decide +kernel)
    (by decide +kernel) lo hi
  have coef : (84227*43/((43+1)/2^((43+1:ℕ).factorization 2)))=329251 := by decide +kernel
  have target : ((2274129/2097152:ℚ)*((43:ℕ):ℚ)/(((43:ℕ):ℚ)+1))=(8889777/8388608:ℚ) := by norm_num
  have branch := (child 43 (by decide) V d N valid hd ch val)
  rw [coef,target] at branch
  exact branch budget below above

theorem close_both (child : H4) {Q : Finset ℕ} {d N : ℕ}
    (allowed : ∀p∈Q,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (head : ({5,7,11,13,19,31,37,43}:Finset ℕ)⊆Q) (lower : ∀p∈Q\({5,7,11,13,19,31,37,43}:Finset ℕ),47≤p)
    (hd : d∈Q\({5,7,11,13,19,31,37,43}:Finset ℕ)) (ch : d%3=2) (val : (d+1).factorization 3=1)
    (div : d*(∏p∈Q,(p+1)) ∣ 2^N*81*(∏p∈Q,p))
    (lo : (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏p∈Q,(((p:ℚ)+1)/p))) (hi : (∏p∈Q,(((p:ℚ)+1)/p)) < (243/128:ℚ)) : False := by
  let V := Q\({5,7,11,13,19,31,37,43}:Finset ℕ)
  have valid (p : ℕ) (hp : p∈V) : p.Prime ∧ 47≤p ∧ p∉({137,547}:Finset ℕ) := by
    obtain ⟨pp,_,ex⟩ := allowed p (mem_sdiff.mp hp).1
    exact ⟨pp,lower p hp,fun bad=>ex (mem_insert_of_mem bad)⟩
  have budget := tail_dvd (g:=65835) (K:=641173) head (by decide)
    (by decide +kernel) (by decide +kernel) div
  obtain ⟨below,above⟩ := tail_window (T:=(17311671/16777216:ℚ)) head (by decide +kernel)
    (by decide +kernel) lo hi
  exact child V d N valid hd ch val budget below above

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1.H1 := by
  intro force eleven single both Q d N allowed hd ch val div lo hi
  obtain ⟨core, early | late⟩ := force Q d N allowed hd ch val div lo hi
  · obtain ⟨rfl,cut⟩ := early
    exact close_eleven eleven allowed core cut div lo hi
  obtain ⟨_,large,alternatives,cut⟩ := late
  let B : Finset ℕ := {5,7,11,13,19,31}
  let X : Finset ℕ := {5,7,11,13,19,31,37,43}
  have dX : d ∉ X := by
    intro h
    have m : ∀ p∈X, p<47 := by decide
    exact (Nat.not_lt_of_le large) (m d h)
  have separate (Y : Finset ℕ) (sub : Y⊆X)
      (yes : ∀ q∈X, q∈Q → q∈Y) : d∈Q\Y ∧ ∀q∈Q\Y, 47≤q := by
    refine ⟨mem_sdiff.mpr ⟨hd,fun hy => dX (sub hy)⟩,?_⟩
    intro q hq
    obtain ⟨qQ,qY⟩ := mem_sdiff.mp hq
    exact cut q (mem_sdiff.mpr ⟨qQ,fun qX => qY (yes q qX qQ)⟩)
  by_cases a : 37∈Q
  · by_cases b : 43∈Q
    · have sub : X ⊆ Q := by
        intro q h
        have opts : q∈B ∨ q=37 ∨ q=43 := by
          simpa only [X,B,mem_insert,mem_singleton,or_assoc] using h
        rcases opts with h|rfl|rfl
        · exact core h
        · exact a
        · exact b
      exact close_both both allowed sub cut (mem_sdiff.mpr ⟨hd,dX⟩) ch val div lo hi
    · let Y : Finset ℕ := {5,7,11,13,19,31,37}
      have sub : Y⊆Q := by
        intro q h
        have opts : q∈B ∨ q=37 := by
          simpa only [Y,B,mem_insert,mem_singleton,or_assoc] using h
        exact opts.elim (fun m => core m) (fun e => e.symm ▸ a)
      obtain ⟨mark,floor⟩ := separate Y (by decide) (by
        intro q h qQ
        have opts : q∈Y ∨ q=43 := by
          simpa only [X,Y,mem_insert,mem_singleton,or_assoc] using h
        exact opts.resolve_right (fun eq => b (eq ▸ qQ)))
      exact close_only37 single allowed sub floor mark ch val div lo hi
  · have b := alternatives.resolve_left a
    let Y : Finset ℕ := {5,7,11,13,19,31,43}
    have sub : Y⊆Q := by
      intro q h
      have opts : q∈B ∨ q=43 := by
        simpa only [Y,B,mem_insert,mem_singleton,or_assoc] using h
      exact opts.elim (fun m => core m) (fun e => e.symm ▸ b)
    obtain ⟨mark,floor⟩ := separate Y (by decide) (by
      intro q h qQ
      have opts : q∈Y ∨ q=37 := by
        simp only [X,Y,mem_insert,mem_singleton] at h ⊢
        tauto
      exact opts.resolve_right (fun eq => a (eq ▸ qQ)))
    exact close_only43 single allowed sub floor mark ch val div lo hi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1
