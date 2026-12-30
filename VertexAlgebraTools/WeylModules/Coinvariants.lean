module

public import VertexAlgebraTools.Constructions.SuperTensorHomomorphisms
public import VertexAlgebraTools.WeylModules.UniversalProperty

import VertexAlgebraTools.OperatorProducts.TensorEvaluations

/-!
# Coinvariants of a tensor product with an induced module

Let `D` be a list of linear operator products that satisfies the Jacobi identity, for example the operator products of
the currents of a Lie superalgebra `𝔤`. Let the currents act on the letters `m_j` by a representation `ρ` with the space
`U`. Let `W` be a second vertex superalgebra with fields `B a` whose operator products have the same linear terms as
those of the currents. The multiples of the vacuum, for example the levels, can be different.

* `exists_tensorTop`: **every bilinear map from `U` and `W` to a space `P` extends to a linear map on
  `Voa (D.extend ρ) ⊗ W` that annihilates the images of all creation modes of the total currents `a ⊗ 1 + 1 ⊗ B a`.** So
  an element of `U ⊗ W` that is a combination of such images is zero.

In other words, let `C ⊆ Voa (D.extend ρ) ⊗ W` be the span of the images of the creation modes `(a ⊗ 1 + 1 ⊗ B a)₍ₘ₎`,
`m < 0`. The quotient by `C` is the space of coinvariants of these modes. The theorem says that the map from `U ⊗ W` to
the space of coinvariants is injective.

*Proof.* Let `β` be the bilinear map. The linear map `A` on the tensor product is determined by its values on `U ⊗ W`,
because `A(a₍ₘ₎v ⊗ w) = ∓ A(v ⊗ (B a)₍ₘ₎w)` for `m < 0`. To show that it exists, one uses that linear maps on
`Voa (D.extend ρ)` can be constructed from operators with the commutation relations of the creation modes
(`exists_bracketLift`). Here the operators act on the space `Hom(W, W) × Hom(W, P)`. The operator that belongs to `a₍ₘ₎`
is the composition of the linear maps on `W` with `-(B a)₍ₘ₎`, and the letter `m_j₍₋₁₎` maps `(f, g)` to
`(0, β(m_j, f))`. The commutation relations hold, because the vacuum terms of the commutators of two creation operators
vanish. The signs that come from the parities are contained in the operators `signTwist q`, `w ↦ (-1)^{q|w|} w`.

*Source.* For affine Lie algebras this is (3.3) in the proof of Proposition 2.3 of Beauville, *Conformal blocks, fusion
rules and the Verlinde formula*, arXiv:alg-geom/9405001v1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE


section Tensor

open VertexSuperAlgebra
open scoped TensorProduct

variable {K G J : Type*} [Field K] [Algebra ℚ K] {D D' : LinearOPE K G} (ρ : LetterRep D J) {W : Type*}
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-- The operator `w ↦ (-1)^{q|w|} w` for a parity `q`. -/
local notation "ε" => signTwist (𝕜 := K) (V := W)

/-- The commutation of the modes of the fields `B a`, together with the sign operators. -/
private theorem prod_signTwist {B : G → W} (hB : HasOPE D' B) (hp : D'.par = D.par) (hl : D'.lin = D.lin) (a b : G)
    {m n : ℤ} (hm : m < 0) (hn : n < 0) (w : W) :
    prod (𝕜 := K) n (B b) (ε (D.par b) (prod (𝕜 := K) m (B a) (ε (D.par a) w))) =
      D.sg a b • prod (𝕜 := K) m (B a) (ε (D.par a) (prod (𝕜 := K) n (B b) (ε (D.par b) w))) -
        Finsupp.linearCombination K (fun c => prod (𝕜 := K) (m + n) (B c) (ε (D.par c) w)) (D.lin a b) := by
  have hpar : ∀ a, proj (𝕜 := K) (D.par a) (B a) = B a := fun a => hp ▸ hB.homog a
  have h1 := hB.comm a b m n (ε (D.par a + D.par b) w)
  rw [D'.const_eq_zero_of_neg _ _ hm hn, zero_smul, add_zero, hp, hl] at h1
  have h2 : Finsupp.linearCombination K (fun c => prod (𝕜 := K) (m + n) (B c) (ε (D.par c) w)) (D.lin a b) =
      Finsupp.linearCombination K (fun c => prod (𝕜 := K) (m + n) (B c) (ε (D.par a + D.par b) w))
        (D.lin a b) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun c hc => by rw [D.lin_par a b c hc]
  rw [signTwist_prod _ (hpar a), signTwist_prod _ (hpar b), signTwist_signTwist, signTwist_signTwist,
    Parity.add_comm (D.par b), map_smul, map_smul, h1, h2, smul_smul, sg, Parity.koszulSign_mul_self, one_smul,
    add_sub_cancel_right, Parity.koszulSign_comm]

variable {P : Type*} [AddCommGroup P] [Module K P] (β : (J →₀ K) →ₗ[K] W →ₗ[K] P)

variable (D) in
/-- The operators on the space `Hom(W, W) × Hom(W, P)` that belong to the creation operators of `Voa (D.extend ρ)`, for
a bilinear map `β` from the space of `ρ` and `W` to `P`. The operator for a generator `a` of `D` is the composition with
the mode `-a₍ₘ₎` of the field `B a` on `W`. The letter `m_j₍₋₁₎` maps a pair `(f, g)` to the pair `(0, β(m_j, f))`, and
the letters `m_j₍ₘ₎`, `m ≤ -2`, act by zero. The composition with the operators `ε q` gives the signs. -/
private def pairOp (B : G → W) : G ⊕ J → ℤ → Module.End K ((W →ₗ[K] W) × (W →ₗ[K] P))
  | .inl a, m => -((LinearMap.lcomp K W (prod (𝕜 := K) m (B a) ∘ₗ ε (D.par a))).prodMap
      (LinearMap.lcomp K P (prod (𝕜 := K) m (B a) ∘ₗ ε (D.par a))))
  | .inr j, m => if m = -1 then
      LinearMap.prod 0 (LinearMap.lcomp K P (ε (ρ.par j)) ∘ₗ LinearMap.compRight K (β (Finsupp.single j 1)) ∘ₗ
        LinearMap.fst K (W →ₗ[K] W) (W →ₗ[K] P)) else 0

private theorem pairOp_inl_fst (B : G → W) (a : G) (m : ℤ) (h : (W →ₗ[K] W) × (W →ₗ[K] P)) (w : W) :
    (pairOp D ρ β B (.inl a) m h).1 w = -h.1 (prod (𝕜 := K) m (B a) (ε (D.par a) w)) := rfl

private theorem pairOp_inl_snd (B : G → W) (a : G) (m : ℤ) (h : (W →ₗ[K] W) × (W →ₗ[K] P)) (w : W) :
    (pairOp D ρ β B (.inl a) m h).2 w = -h.2 (prod (𝕜 := K) m (B a) (ε (D.par a) w)) := rfl

private theorem pairOp_inr_fst (B : G → W) (j : J) (h : (W →ₗ[K] W) × (W →ₗ[K] P)) :
    (pairOp D ρ β B (.inr j) (-1) h).1 = 0 := rfl

private theorem pairOp_inr_snd (B : G → W) (j : J) (h : (W →ₗ[K] W) × (W →ₗ[K] P)) (w : W) :
    (pairOp D ρ β B (.inr j) (-1) h).2 w = β (Finsupp.single j 1) (h.1 (ε (ρ.par j) w)) := rfl

private theorem pairOp_inr_of_ne (B : G → W) (j : J) {m : ℤ} (hm : m ≠ -1) : pairOp D ρ β B (.inr j) m = 0 :=
  ite_eq_right hm

/-- The operators for a generator of `D` and for a letter supercommute. -/
private theorem pairOp_inl_inr {B : G → W} (hB : ∀ a, proj (𝕜 := K) (D.par a) (B a) = B a) (a : G) (j : J) (m n : ℤ)
    (h : (W →ₗ[K] W) × (W →ₗ[K] P)) : pairOp D ρ β B (.inl a) m (pairOp D ρ β B (.inr j) n h) =
      Parity.koszulSign K (D.par a) (ρ.par j) • pairOp D ρ β B (.inr j) n (pairOp D ρ β B (.inl a) m h) := by
  by_cases hn : n = -1
  · subst hn
    refine Prod.ext (LinearMap.ext fun w => ?_) (LinearMap.ext fun w => ?_)
    · rw [pairOp_inl_fst, pairOp_inr_fst, Prod.smul_fst, pairOp_inr_fst, smul_zero, LinearMap.zero_apply,
        LinearMap.zero_apply, neg_zero]
    · rw [pairOp_inl_snd, pairOp_inr_snd, Prod.smul_snd, LinearMap.smul_apply, pairOp_inr_snd, pairOp_inl_fst,
        signTwist_prod _ (hB a), signTwist_signTwist, signTwist_signTwist, Parity.add_comm (ρ.par j), map_smul,
        map_smul, map_neg, smul_neg, Parity.koszulSign_comm]
  · rw [pairOp_inr_of_ne ρ β B j hn, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]

/-- The relation `prod_signTwist` for the values of a linear map. -/
private theorem map_prod_signTwist {P : Type*} [AddCommGroup P] [Module K P] (g : W →ₗ[K] P) {B : G → W}
    (hB : HasOPE D' B) (hp : D'.par = D.par) (hl : D'.lin = D.lin) (a b : G) {m n : ℤ} (hm : m < 0) (hn : n < 0)
    (w : W) : g (prod (𝕜 := K) n (B b) (ε (D.par b) (prod (𝕜 := K) m (B a) (ε (D.par a) w)))) =
      D.sg a b • g (prod (𝕜 := K) m (B a) (ε (D.par a) (prod (𝕜 := K) n (B b) (ε (D.par b) w)))) +
        Finsupp.linearCombination K (fun c => -g (prod (𝕜 := K) (m + n) (B c) (ε (D.par c) w)))
          (D.lin a b) := by
  have h1 : Finsupp.linearCombination K (fun c => -g (prod (𝕜 := K) (m + n) (B c) (ε (D.par c) w)))
      (D.lin a b) = -g (Finsupp.linearCombination K
        (fun c => prod (𝕜 := K) (m + n) (B c) (ε (D.par c) w)) (D.lin a b)) := by
    rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => smul_neg _ _
  rw [prod_signTwist hB hp hl a b hm hn, h1, map_sub, map_smul, sub_eq_add_neg]

/-- The operators have the commutation relations of the creation operators. -/
private theorem pairOp_comm {B : G → W} (hB : HasOPE D' B) (hp : D'.par = D.par) (hl : D'.lin = D.lin) (x y : G ⊕ J)
    (m n : ℤ) (hm : m < 0) (hn : n < 0) (h : (W →ₗ[K] W) × (W →ₗ[K] P)) :
    pairOp D ρ β B x m (pairOp D ρ β B y n h) = (D.extend ρ).sg x y • pairOp D ρ β B y n (pairOp D ρ β B x m h) +
      Finsupp.linearCombination K (fun c => pairOp D ρ β B c (m + n) h) ((D.extend ρ).lin x y) := by
  have hpar : ∀ a, proj (𝕜 := K) (D.par a) (B a) = B a := fun a => hp ▸ hB.homog a
  -- the letters `m_j₍ₖ₎` with `k ≤ -2` act by zero
  have h0 : ∀ l : J →₀ K, Finsupp.linearCombination K (fun c => pairOp D ρ β B c (m + n) h) (l.mapDomain .inr) = 0 :=
    fun l => by
      rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      change l j • pairOp D ρ β B (.inr j) (m + n) h = 0
      rw [pairOp_inr_of_ne ρ β B j (by omega), LinearMap.zero_apply, smul_zero]
  rcases x with a | i <;> rcases y with b | j
  · refine Prod.ext (LinearMap.ext fun w => ?_) (LinearMap.ext fun w => ?_)
    · rw [Prod.fst_add, LinearMap.add_apply, extend_lin_inl_inl, Finsupp.linearCombination_mapDomain,
        show (Finsupp.linearCombination K ((fun c => pairOp D ρ β B c (m + n) h) ∘ Sum.inl) (D.lin a b)).1 w = _ from
          Finsupp.apply_linearCombination K
            (LinearMap.applyₗ (R := K) w ∘ₗ LinearMap.fst K (W →ₗ[K] W) (W →ₗ[K] P)) _ _,
        pairOp_inl_fst, pairOp_inl_fst, neg_neg, Prod.smul_fst, LinearMap.smul_apply, pairOp_inl_fst, pairOp_inl_fst,
        neg_neg]
      exact map_prod_signTwist h.1 hB hp hl a b hm hn w
    · rw [Prod.snd_add, LinearMap.add_apply, extend_lin_inl_inl, Finsupp.linearCombination_mapDomain,
        show (Finsupp.linearCombination K ((fun c => pairOp D ρ β B c (m + n) h) ∘ Sum.inl) (D.lin a b)).2 w = _ from
          Finsupp.apply_linearCombination K
            (LinearMap.applyₗ (R := K) w ∘ₗ LinearMap.snd K (W →ₗ[K] W) (W →ₗ[K] P)) _ _,
        pairOp_inl_snd, pairOp_inl_snd, neg_neg, Prod.smul_snd, LinearMap.smul_apply, pairOp_inl_snd, pairOp_inl_snd,
        neg_neg]
      exact map_prod_signTwist h.2 hB hp hl a b hm hn w
  · rw [extend_lin_inl_inr, h0, add_zero]
    exact pairOp_inl_inr ρ β hpar a j m n h
  · rw [extend_lin_inr_inl, map_smul, h0, smul_zero, add_zero, pairOp_inl_inr ρ β hpar b i n m h, smul_smul]
    change _ = (Parity.koszulSign K (ρ.par i) (D.par b) * _) • _
    rw [Parity.koszulSign_comm K (ρ.par i), Parity.koszulSign_mul_self, one_smul]
  · -- two letters
    have h1 : ∀ (i j : J) (m n : ℤ), pairOp D ρ β B (.inr i) m (pairOp D ρ β B (.inr j) n h) = 0 := fun i j m n => by
      by_cases hn : n = -1
      · by_cases hm : m = -1
        · subst hn hm
          refine Prod.ext rfl (LinearMap.ext fun w => ?_)
          rw [pairOp_inr_snd, pairOp_inr_fst, LinearMap.zero_apply, map_zero]
          rfl
        · rw [pairOp_inr_of_ne ρ β B i hm, LinearMap.zero_apply]
      · rw [pairOp_inr_of_ne ρ β B j hn, LinearMap.zero_apply, map_zero]
    rw [h1, h1, smul_zero, zero_add, extend_lin_inr_inr, map_zero]

/-- **Tensor products of a module that is induced from its top.** Let the currents `a` of `D` act on the letters `m_j`
by the representation `ρ` with the space `U`, and let `B a` be fields of a second vertex superalgebra `W` whose operator
products have the same linear terms. The multiples of the vacuum in the simple and in the double poles can be different.
Consider the total currents `a ⊗ 1 + 1 ⊗ B a` in the tensor product. Every bilinear map `β` from `U` and `W` to a space
`P` extends to a linear map on `Voa (D.extend ρ) ⊗ W` that annihilates the images of all creation modes of the total
currents. In particular, an element of `U ⊗ W` that is a combination of images of creation modes of the total currents
is zero. -/
theorem exists_tensorTop (h : IsLie D) {B : G → W} (hB : HasOPE D' B) (hp : D'.par = D.par) (hl : D'.lin = D.lin) :
    ∃ A : (D.extend ρ).Voa ⊗[K] W →ₗ[K] P, (∀ u w, A (letterMap ρ u ⊗ₜ w) = β u w) ∧
      ∀ (a : G) (m : ℤ) (z), m < 0 → A (prod (𝕜 := K) m (Voa.gen (D.extend ρ) (.inl a) ⊗ₜ[K] vac (𝕜 := K) +
        vac (𝕜 := K) ⊗ₜ[K] B a) z) = 0 := by
  have hpar : ∀ a, proj (𝕜 := K) (D.par a) (B a) = B a := fun a => hp ▸ hB.homog a
  obtain ⟨Λ, h1, h2⟩ := exists_bracketLift (h.extend ρ) (pairOp D ρ β B)
    (fun x y m n hm hn v => pairOp_comm ρ β hB hp hl x y m n hm hn v) (LinearMap.id, 0)
  -- the linear map on the tensor product: on `v ⊗ w` with a vector `v` of the parity `r` it is `Λ(v)₂((-1)^{r|w|} w)`
  obtain ⟨A, hA⟩ : ∃ A : (D.extend ρ).Voa ⊗[K] W →ₗ[K] P, ∀ (r : Parity) (v : (D.extend ρ).Voa) (w : W),
      proj (𝕜 := K) r v = v → A (v ⊗ₜ w) = (Λ v).2 (ε r w) := by
    let A' : Parity → (D.extend ρ).Voa ⊗[K] W →ₗ[K] P := fun q => TensorProduct.lift
      (LinearMap.lcomp K P (ε q) ∘ₗ LinearMap.snd K (W →ₗ[K] W) (W →ₗ[K] P) ∘ₗ Λ ∘ₗ proj (𝕜 := K) q)
    have hA' : ∀ q v w, A' q (v ⊗ₜ w) = (Λ (proj (𝕜 := K) q v)).2 (ε q w) := fun _ _ _ => rfl
    refine ⟨A' .even + A' .odd, fun r v w hr => ?_⟩
    rw [LinearMap.add_apply, hA', hA']
    cases r
    · rw [hr, proj_eq_zero_of_homog (by decide) hr, map_zero]; exact add_zero _
    · rw [hr, proj_eq_zero_of_homog (by decide) hr, map_zero]; exact zero_add _
  refine ⟨A, fun u w => ?_, fun a m z hm => ?_⟩
  · induction u using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
    | add u v hu hv => rw [map_add, map_add, TensorProduct.add_tmul, map_add, hu, hv, LinearMap.add_apply]
    | single j c =>
      have h3 : (Λ (letterVec ρ j)).2 (ε (ρ.par j) w) = β (Finsupp.single j 1) w := by
        have h4 : Λ (letterVec ρ j) = pairOp D ρ β B (.inr j) (-1) (LinearMap.id, 0) := by
          rw [← h1]; exact h2 (.inr j) (-1) (Voa.vac _) (by norm_num)
        rw [h4, pairOp_inr_snd, signTwist_self]; rfl
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, letterMap_single,
        ← TensorProduct.smul_tmul', map_smul, hA (ρ.par j) _ _ (Voa.gen_homog (D.extend ρ) (.inr j)), h3,
        LinearMap.smul_apply]
  · induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_zero]
    | tmul v w =>
      -- it is enough to consider homogeneous vectors `v`
      have key : ∀ (r : Parity) (v : (D.extend ρ).Voa), proj (𝕜 := K) r v = v → A (prod (𝕜 := K) m
          (Voa.gen (D.extend ρ) (.inl a) ⊗ₜ[K] vac (𝕜 := K) + vac (𝕜 := K) ⊗ₜ[K] B a) (v ⊗ₜ w)) = 0 := by
        intro r v hr
        have h3 : proj (𝕜 := K) (D.par a + r) (prod (𝕜 := K) m (Voa.gen (D.extend ρ) (.inl a)) v) =
            prod (𝕜 := K) m (Voa.gen (D.extend ρ) (.inl a)) v :=
          isHomog_prod m (Voa.gen_homog (D.extend ρ) (.inl a)) hr
        rw [map_add, LinearMap.add_apply, tensor_prod_vac_right_tmul, tensor_prod_vac_left_homog_tmul m (hpar a) hr,
          map_add, map_smul, hA _ _ _ h3, hA _ _ _ hr, Voa.prod_gen, h2 _ _ _ hm, pairOp_inl_snd, signTwist_signTwist,
          ← Parity.add_assoc, Parity.add_self, Parity.even_add, signTwist_prod _ (hpar a), map_smul, smul_smul,
          Parity.koszulSign_comm K r, Parity.koszulSign_mul_self, one_smul, neg_add_cancel]
      rw [← proj_add (𝕜 := K) v, TensorProduct.add_tmul, map_add, map_add, key _ _ (proj_self _ v),
        key _ _ (proj_self _ v), add_zero]

end Tensor

end VertexAlgebraTools.LinearOPE
