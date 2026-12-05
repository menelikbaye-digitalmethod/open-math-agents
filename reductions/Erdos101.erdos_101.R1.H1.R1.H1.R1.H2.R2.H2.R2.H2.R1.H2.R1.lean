import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1

/-!
# Matched pencils in polynomial general position, or a captured curve

For any prescribed finite k, a positive density of bases shares k witness centers
with no three collinear. At each of those centers a single partial bijection governs
both directions of every surviving base. Four centers can thus form a projective
frame. More generally the residual inverse theorem may choose k and a test degree D
in light of its density inputs. Either a degree-D curve already captures a positive
fraction of all sites or no nonzero degree-D polynomial vanishes on (D+1)(D+2)/2
of the chosen centers. Taking D=2 excludes six centers on any conic.

At stage j, exclude the previously selected centers and their pair lines. At most
j + 4 j² sites are excluded because each line contains at most four sites. Double
counting supplies a fresh common center while preserving a ρ/2 fraction of the
bases. To enforce polynomial general position choose, for every undersized subset of
the current centers, a nonzero degree-D polynomial vanishing on that subset. There
are at most 2^k such polynomial tests. If their individual zero sets are all sparse,
the next center can avoid the union, and one interpolation correction extends arbitrary
previous prescribed values to it. Choose the partial matchings one center at a time; the matching
loss 1/16 yields (ρ/32)^k overall, where a witness row has at least ρn entries.

Credit: @CodeWhale44. Developed with Codex. The unmarked construction is due to
@tsik2011-dev (PR #56874). The four-key selection principle used for individual
matchings was registered by @proxical (PR #54931) and proved by @mijuny (PR #60671).
Our companion formalizes the selection step with independent finite-product counting.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

def H1 : Prop :=
  ∀ {E : Type} (D k : ℕ) (P : Finset E) (U S A B : Finset ℝ²)
    (a : E → A) (b : E → B) (W : E → Finset ℝ²) (X Y : E → ℝ² → ℝ²)
    (n : ℕ) (ρ : ℝ) (hn : 0<n) (hρ : 0<ρ) (ne : P.Nonempty) (hU : U.card ≤ n)
    (hUS : U ⊆ S) (hAS : A ⊆ S) (hBS : B ⊆ S) (hAB : Disjoint A B)
    (hUA : Disjoint U A) (hUB : Disjoint U B) (cap : NonCollinearFor 5 (S:Set ℝ²))
    (rows : ∀ e∈P,W e ⊆ U) (rich : ∀ e∈P,ρ*n ≤ (W e).card)
    (off : ∀ e∈P,∀ z∈W e,z ∉ line[ℝ,(a e : ℝ²),(b e : ℝ²)])
    (hx : ∀ e∈P,∀ z∈W e,X e z ∈ A ∧ X e z ∈ line[ℝ,z,(b e : ℝ²)])
    (hy : ∀ e∈P,∀ z∈W e,Y e z ∈ B ∧ Y e z ∈ line[ℝ,z,(a e : ℝ²)])
    (big : 4*((k:ℝ)+4*(k:ℝ)^2) ≤ ρ*n),
    (∃ F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤D ∧ ρ*n/(4*(2:ℝ)^k) ≤ (U.filter fun z=>eval (fun i=>z i) F=0).card) ∨
    ∃ C ⊆ U, C.card=k ∧ (∀ p q : ℝ², (C.filter fun z=> z∈line[ℝ,p,q]).card ≤ 2) ∧
    (∀ F : MvPolynomial (Fin 2) ℝ, F≠0 → F.totalDegree≤D → (C.filter fun z=>eval (fun i=>z i) F=0).card < (D+1)*(D+2)/2) ∧
    ∃ f : ℝ² → ℝ² → ℝ² → Prop, (∀ z∈C, (∀ x y y',f z x y → f z x y' → y=y') ∧
      (∀ x x' y,f z x y → f z x' y → x=x')) ∧ ∃ Q ⊆ P,
      (ρ/32)^k*(P.card:ℝ) ≤ Q.card ∧ ∀ e∈Q, C⊆W e ∧
      ∀ z∈C, f z (a e) (Y e z) ∧ f z (X e z) (b e)

def H2 : Prop :=
  ∀ η κ : ℝ, 0 < η → 0 < κ → ∃ D k d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ c₁ c₂ : W3, c₁ ≠ c₂ →
      ∀ C : Finset ℝ², C ⊆ W3 → C.card = k →
      (∀ p q : ℝ², (C.filter fun z=>z∈line[ℝ,p,q]).card ≤ 2) →
      (∀ F : MvPolynomial (Fin 2) ℝ, F≠0 → F.totalDegree≤D → (C.filter fun z=>eval (fun i=>z i) F=0).card < (D+1)*(D+2)/2) →
      ∀ f : ℝ² → ℝ² → ℝ² → Prop, (∀ z∈C, (∀ x y y', f z x y → f z x y' → y=y') ∧
        (∀ x x' y, f z x y → f z x' y → x=x')) →
      ∀ P : Finset (W1 × W2), κ * (η/64)^k * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ P.card →
        (∀ ab ∈ P, ∃ z : W3, ∃ w : ℝ, w ≠ 0 ∧ w ≠ 1 ∧
          (z : ℝ²) = AffineMap.lineMap (ab.1 : ℝ²) (ab.2 : ℝ²) w ∧
          ∃ S : Finset W3, (η / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ S.card ∧ c₁ ∈ S ∧ c₂ ∈ S ∧
            (∀ t∈C, ∃ r∈S, (r:ℝ²)=t) ∧
            ∀ c ∈ S, (c : ℝ²) ∉ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] ∧
              ∃ x : W1, ∃ y : W2, ∃ u v : ℝ,
                u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧
                (x : ℝ²) = AffineMap.lineMap (ab.2 : ℝ²) (c : ℝ²) u ∧
                (y : ℝ²) = AffineMap.lineMap (ab.1 : ℝ²) (c : ℝ²) v ∧
                w * u * (1 - v) + (1 - w) * (1 - u) * v ≠ 0 ∧
                ((c:ℝ²)∈C → f c ab.1 y ∧ f c x ab.2)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1.H2 := by
  classical
  intro select curve η κ hη hκ
  obtain ⟨D,k,d,c,hc,N,endgame⟩ := curve η κ hη hκ
  obtain ⟨M,hM⟩ := exists_nat_ge (8*((k:ℝ)+4*(k:ℝ)^2)/η)
  let c₀ := min c (η/(8*(2:ℝ)^k))
  refine ⟨max D d,c₀,lt_min hc (by positivity),max 1 (max M N),?_⟩
  intro W1 W2 W3 h12 h13 h23 hN h5 c₁ c₂ hcd P hP data
  let V := W1 ∪ W2 ∪ W3
  have n1 : 1 ≤ V.card := (le_max_left _ _).trans hN
  have hMN : max M N ≤ V.card := (le_max_right _ _).trans hN
  have large : 4*((k:ℝ)+4*(k:ℝ)^2) ≤ (η/2)*V.card := by
    have le : (M:ℝ) ≤ (V.card:ℝ) := by exact_mod_cast (le_max_left M N).trans hMN
    have := (div_le_iff₀ hη).mp (hM.trans le)
    nlinarith
  have pos : P.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (show (0:ℝ)<P.card from lt_of_lt_of_le (by have n := Nat.lt_of_lt_of_le Nat.zero_lt_one n1; change 0 < κ*(V.card : ℝ)^2; positivity) hP)
  let a (e : P) : W1 := e.1.1
  let b (e : P) : W2 := e.1.2
  choose z w hw0 hw1 hzw S hs sc₁ sc₂ wit using fun e:P => data e e.2
  choose x y u v hu0 hu1 hv0 hv1 hx hy hdet using fun (e:P) (r:S e) => (wit e r r.2).2
  let emb : W3 ↪ ℝ² := ⟨Subtype.val,Subtype.val_injective⟩
  let W (e:P) := (S e).map emb
  have sub (e:P) : W e ⊆ W3 := by
    intro r hr
    obtain ⟨s,_,rfl⟩ := mem_map.mp hr
    exact s.2
  have belongs (e:P) (r:ℝ²) (hr:r∈W e) : (⟨r,sub e hr⟩:W3) ∈ S e := by
    obtain ⟨s,hs',eq⟩ := mem_map.mp hr
    have e' : s = (⟨r,sub e hr⟩:W3) := Subtype.ext eq
    exact e' ▸ hs'
  let recover (e:P) (r:ℝ²) (hr:r∈W e) : S e := ⟨⟨r,sub e hr⟩,belongs e r hr⟩
  let X (e:P) (r:ℝ²) : ℝ² := if hr:r∈W e then (x e (recover e r hr):ℝ²) else 0
  let Y (e:P) (r:ℝ²) : ℝ² := if hr:r∈W e then (y e (recover e r hr):ℝ²) else 0
  have h1T : W1 ⊆ V := (Finset.subset_union_left).trans Finset.subset_union_left
  have h2T : W2 ⊆ V := (Finset.subset_union_right).trans Finset.subset_union_left
  have h3T : W3 ⊆ V := Finset.subset_union_right
  have onRay (p q : ℝ²) (t : ℝ) : AffineMap.lineMap p q t ∈ line[ℝ,q,p] :=
    AffineMap.lineMap_mem _ (right_mem_affineSpan_pair ℝ q p) (left_mem_affineSpan_pair ℝ q p)
  have A (e:P) (r:ℝ²) (hr:r∈W e) : X e r ∈ W1 ∧ X e r ∈ line[ℝ,r,(b e:ℝ²)] := by
    simp only [X,dif_pos hr]
    refine ⟨(x e _).2,?_⟩
    rw [hx]
    exact onRay _ _ _
  have B (e:P) (r:ℝ²) (hr:r∈W e) : Y e r ∈ W2 ∧ Y e r ∈ line[ℝ,r,(a e:ℝ²)] := by
    simp only [Y,dif_pos hr]
    refine ⟨(y e _).2,?_⟩
    rw [hy]
    exact onRay _ _ _
  obtain finished|⟨C,hCU,hcard,geom,curvepos,f,bij,Q,hQsub,hQ,hit⟩ := select D k (univ:Finset P) W3 V W1 W2 a b W X Y
    V.card (η/2) n1 (by positivity) (by obtain ⟨p,hp⟩ := pos; exact ⟨⟨p,hp⟩,mem_univ _⟩)
    (card_le_card h3T) h3T h1T h2T h12 h13.symm h23.symm h5
    (fun e _=>sub e) (fun e _=> by simpa [W,V] using hs e)
    (fun e _ r hr=> (wit e _ (belongs e r hr)).1)
    (fun e _ r hr=> A e r hr) (fun e _ r hr=> B e r hr) large
  · obtain ⟨F,Fn,Fd,Fhits⟩ := finished
    refine ⟨F,Fn,Fd.trans (le_max_left D d),?_⟩
    have monotone : (W3.filter fun z=>eval (fun i=>z i) F=0).card ≤ (V.filter fun z=>eval (fun i=>z i) F=0).card :=
      card_le_card (filter_subset_filter _ h3T)
    calc
      c₀*(V.card:ℝ) ≤ (η/(8*(2:ℝ)^k))*(V.card:ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (η/2)*(V.card:ℝ)/(4*(2:ℝ)^k) := by ring
      _ ≤ ((W3.filter fun z=>eval (fun i=>z i) F=0).card:ℝ) := Fhits
      _ ≤ _ := by exact_mod_cast monotone
  let descend : P ↪ W1 × W2 := ⟨Subtype.val,Subtype.val_injective⟩
  have hratio : (η/64)^k*(P.card:ℝ) ≤ Q.card := by
    simpa [show η/2/32=η/64 by ring] using hQ
  have hdens : κ*(η/64)^k*(V.card:ℝ)^2 ≤ ((Q.map descend).card:ℝ) := by
    rw [card_map]
    have := mul_le_mul_of_nonneg_left hP (show 0 ≤ (η/64)^k by positivity)
    change (η/64)^k*(κ*(V.card:ℝ)^2) ≤ (η/64)^k*P.card at this
    linarith [this.trans hratio]
  suffices won : ∃ F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤d ∧
      c*(V.card:ℝ) ≤ (V.filter fun z=>eval (fun i=>z i) F=0).card by
    obtain ⟨F,Fn,Fd,hits⟩ := won
    exact ⟨F,Fn,Fd.trans (le_max_right _ _),(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hits⟩
  apply endgame W1 W2 W3 h12 h13 h23 ((le_max_right M N).trans hMN) h5 c₁ c₂ hcd C hCU hcard geom curvepos f bij (Q.map descend) hdens
  intro ab hab
  obtain ⟨e,he,rfl⟩ := mem_map.mp hab
  refine ⟨z e,w e,hw0 e,hw1 e,hzw e,S e,hs e,sc₁ e,sc₂ e,?_,?_⟩
  · intro r hr
    obtain ⟨s,hs',eq⟩ := mem_map.mp ((hit e he).1 hr)
    exact ⟨s,hs',eq⟩
  · intro r hr
    let rr : S e := ⟨r,hr⟩
    refine ⟨(wit e r hr).1,x e rr,y e rr,u e rr,v e rr,hu0 e rr,hu1 e rr,hv0 e rr,hv1 e rr,
      hx e rr,hy e rr,hdet e rr,?_⟩
    intro rc
    have hW : (r:ℝ²)∈W e := mem_map_of_mem emb hr
    have eq : recover e r hW = rr := Subtype.ext (Subtype.ext rfl)
    have rel := (hit e he).2 r rc
    simp only [X,Y,dif_pos hW,eq] at rel
    exact rel

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1_H2_R1
