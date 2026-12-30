module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistComplexRange
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowest
public import W1Infinity.BRST.LineOperators.Spaces.LettersTensor
public import VertexAlgebraTools.OperatorProducts.VacuumFunctional

import Mathlib.Tactic.Ring

/-!
# The coefficient of a ghost in the BRST operator without the character

Let `ρ` be a representation of `𝔤𝔩(M+n|L)`, `V` the affine algebra of `𝔭` with the letters of `ρ` (`NegExt`), and `C`
the BRST complex with these letters (`ComplexExt`). The complex is the tensor product `M ⊗ Gh` of the affine algebra `M`
of `𝔤𝔩(M+n|L)` with the letters and of the algebra `Gh` of the ghosts of `𝔪` (`complexExtTensor`). For a matrix unit
`a ∈ 𝔪` this file defines the linear map

    Φ_a = (id ⊗ λ_a) ∘ Q₀ : V → M,

where `Q₀ = plainQ` is the BRST operator without the character and `λ_a` the coefficient of the ghost `c^a₍₋₁₎` in
`Gh` (`ghostCoeff`), and computes it on the vectors that the argument needs. The map `id ⊗ λ_a` is the partial
evaluation `evalSnd` by the linear form `λ_a`; it is called the contraction with `λ_a`.

* `ghostCoeff`: **the coefficient `λ_a(v) = ε(b_a₍₀₎ v)` of `c^a₍₋₁₎`**, where `ε` is the vacuum expectation value
  (`voaVacExp`). It is `(-1)^{|a|}` on `c^a` and zero on the other ghosts `c^d` (`ghostCoeff_c`), and it vanishes on
  the images `G₍ₘ₎ v`, `m < 0`, of the bilinears `G = b_j₍₋₁₎c^i` (`ghostCoeff_E`).
* `evalSnd_hat`: the hatted current `Ê_x = E_x + ∑ b c` of the complex acts, after the contraction with `λ_a`,
  by its creation modes as the current `E_x` of `M`: the bilinears of the ghosts drop out.
* `plainQ_letterMap`: **`Q₀ m = ∑_a c^a₍₋₁₎ (E_a m)` on the letters.**
* `plainCoeff`, `plainCoeff_op`, `plainCoeff_letterMap`, `plainCoeff_negWordOp`: **`Φ_a` commutes up to signs with the
  creation modes of the currents of the columns**, and `Φ_a(m) = ± E_a m` on the letters, with the signs `ghostSign`
  of the letters. So `Φ_a(u m) = ± u (E_a m)` for a word `u` in the creation modes of the currents of the columns.
* `evalSnd_mem_twistGlRange`, `plainCoeff_mem_twistGlRange`: the contraction maps the span `R₊C` of the images of
  the letters `e_{u,m}` of the twist in the complex into their span `R₊M` in `M` (`twistGlRange`), and `Φ_a` maps
  `R₊V` into `R₊M`.

*Proof.* `Q₀` (super)commutes with the modes of the hatted currents of the columns (`plainQ_prod`), and
`complexExtTensor` is a homomorphism. The bilinear part `G` of a hatted current has the creation modes
`G₍ₘ₎ = ∑_{k ≥ 0} (b_j₍₋₁₋ₖ₎ c^i₍ₘ₊ₖ₎ ± c^i₍ₘ₋₁₋ₖ₎ b_j₍ₖ₎)`, `m < 0` (`borcherds_normal_order`); every term starts
with a creation operator of a ghost, which `ε` annihilates. The derivation `b_a₍₀₎` maps `G` to a multiple of a ghost
`b_j`, whose creation modes `ε` annihilates as well. On the letters the formula for `Q₀` is the formula of the BRST
operator on vectors without ghosts (`MatterCurrents.Q_of_no_ghosts`): the matter currents act on the letters by their
zero modes. The ghost `c^a₍₋₁₎` passes the letter `m_j` in the tensor product with the sign `(-1)^{|c^a||m_j|}`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Functionals of the ghosts -/

section Ghosts

variable {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {A : Type*} [Fintype A] [DecidableEq A] {g : SuperLie A 𝕜}
  {ε : FreePairs 𝕜 g.ghostPar →ₗ[𝕜] 𝕜}

omit [Algebra ℚ 𝕜] in
/-- A linear map that vanishes on all terms of a finite sum vanishes on the sum. -/
theorem map_finiteSum_eq_zero {M N : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    (L : M →ₗ[𝕜] N) {f : ℕ → M} (h : ∀ k, L (f k) = 0) : L (finiteSum f) = 0 := by
  unfold finiteSum
  split_ifs
  · rw [map_sum]; exact Finset.sum_eq_zero fun k _ => h k
  · exact map_zero L

/-- **The product `b_a₍₀₎c^d`** after a linear functional: `ε(b_a₍₀₎c^d) = (-1)^{|d|} δ_{ad} ε(1)`. -/
theorem counit_b_c (a d : A) : ε (prod (𝕜 := 𝕜) 0 ((ghostFields g).b a) ((ghostFields g).c d)) =
    (if a = d then g.s d else 0) * ε (vac (𝕜 := 𝕜)) := by
  have h := (ghostFields g).bc a d 0
  rw [Nat.cast_zero] at h
  rw [h]
  split_ifs with h1 h2 h2
  · rw [map_smul, smul_eq_mul]
  · exact absurd h1.1 h2
  · exact absurd ⟨h2, rfl⟩ h1
  · rw [map_zero, zero_mul]

variable (hε : ∀ (x : A ⊕ A) (m : ℤ) (v : FreePairs 𝕜 g.ghostPar), m < 0 →
  ε (prod (𝕜 := 𝕜) m (Voa.gen (pairOPE 𝕜 g.ghostPar) x) v) = 0)
include hε

/-- **A functional that annihilates the images of the creation operators of the ghosts annihilates the images of the
creation modes of the bilinears** `b_j₍₋₁₎c^i`: by the formula for the modes of a normal ordered product every term
starts with a creation operator of a ghost. -/
theorem counit_E (j i : A) {n : ℤ} (hn : n < 0) (v : FreePairs 𝕜 g.ghostPar) :
    ε (prod (𝕜 := 𝕜) n ((ghostFields g).E j i) v) = 0 := by
  rw [GhostFields.E, borcherds_normal_order (𝕜 := 𝕜) v n ((ghostFields g).b_par j) ((ghostFields g).c_par i)]
  refine map_finiteSum_eq_zero ε fun k => ?_
  rw [map_add, map_smul]
  have h1 := hε (.inr j) (-1 - (k : ℤ)) (prod (𝕜 := 𝕜) (n + k) ((ghostFields g).c i) v) (by omega)
  have h2 := hε (.inl i) (n - 1 - (k : ℤ)) (prod (𝕜 := 𝕜) k ((ghostFields g).b j) v) (by omega)
  change ε (prod (𝕜 := 𝕜) (-1 - (k : ℤ)) (Voa.gen _ (.inr j)) _) +
    _ • ε (prod (𝕜 := 𝕜) (n - 1 - (k : ℤ)) (Voa.gen _ (.inl i)) _) = 0
  rw [h1, h2, smul_zero, add_zero]

/-- **The same after the derivation `b_a₍₀₎`**: `b_a₍₀₎` maps `b_j₍₋₁₎c^i` to a multiple of the ghost `b_j`, and the
images of the creation modes of `b_j` are annihilated as well. -/
theorem counit_b_E (a j i : A) {n : ℤ} (hn : n < 0) (v : FreePairs 𝕜 g.ghostPar) :
    ε (prod (𝕜 := 𝕜) 0 ((ghostFields g).b a) (prod (𝕜 := 𝕜) n ((ghostFields g).E j i) v)) = 0 := by
  rw [prod_zero_deriv (𝕜 := 𝕜) v n ((ghostFields g).b_par a) ((ghostFields g).E_par j i), map_add, map_smul,
    counit_E hε j i hn, smul_zero, add_zero]
  -- the derivation `b_a₍₀₎` on the bilinear
  have h0 : prod (𝕜 := 𝕜) 0 ((ghostFields g).b a) ((ghostFields g).E j i) =
      Parity.koszulSign 𝕜 (g.ghostPar a) (g.ghostPar j) • (if a = i then g.s i else 0) • (ghostFields g).b j := by
    rw [GhostFields.E, prod_zero_deriv (𝕜 := 𝕜) _ (-1) ((ghostFields g).b_par a) ((ghostFields g).b_par j)]
    have h1 := (ghostFields g).bb a j 0
    have h2 := (ghostFields g).bc a i 0
    rw [Nat.cast_zero] at h1 h2
    rw [h1, h2, map_zero, LinearMap.zero_apply, zero_add]
    congr 1
    split_ifs with h3 h4 h4
    · rw [map_smul, prod_vac_neg_one]
    · exact absurd h3.1 h4
    · exact absurd ⟨h4, rfl⟩ h3
    · rw [map_zero, zero_smul]
  rw [h0, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul]
  change _ • _ • ε (prod (𝕜 := 𝕜) n (Voa.gen _ (.inr j)) v) = 0
  rw [hε _ n v hn, smul_zero, smul_zero]

end Ghosts

/-! ### The complex as a tensor product -/

section Complex

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The algebra of `𝔤𝔩(M+n|L)` with the letters of `ρ`**, the first factor of the complex: its operator products. -/
abbrev glExtOPE : LinearOPE K ((Row n I × Row n I) ⊕ J) :=
  (glOPE (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).extend
    (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)

/-- The current `E_x` of the complex is `E_x ⊗ 1` in the tensor product. -/
theorem complexExtTensor_hookCurr (x : Row n I × Row n I) :
    complexExtTensor q Ψ ρ (complexIncl q Ψ ρ (hookCurr p q Ψ x)) =
      Voa.gen (glExtOPE Ψ ρ) (.inl x) ⊗ₜ vac (𝕜 := K) := by
  rw [complexExtTensor_complexIncl, hookCurr, tensorInlHom_apply, superTensorHom_tmul, extendHom_gen,
    VertexAlgHom.map_vac]

/-- The ghosts of the complex are `1 ⊗ b_a` and `1 ⊗ c^a` in the tensor product. -/
theorem complexExtTensor_ghost (a : Pos I q ⊕ Pos I q) :
    complexExtTensor q Ψ ρ (complexIncl q Ψ ρ ((hookGhosts p q Ψ).φ a)) =
      vac (𝕜 := K) ⊗ₜ (ghostFields (posLie K p q)).φ a := by
  rw [complexExtTensor_complexIncl]
  change superTensorHom _ _ (tensorInrHom (𝕜 := K) _) = _
  rw [tensorInrHom_apply, superTensorHom_tmul, VertexAlgHom.map_vac]
  rfl

/-- The bilinears `b_j₍₋₁₎c^i` of the complex are `1 ⊗ b_j₍₋₁₎c^i` in the tensor product. -/
theorem complexExtTensor_E (j i : Pos I q) :
    complexExtTensor q Ψ ρ (complexIncl q Ψ ρ ((hookGhosts p q Ψ).E j i)) =
      vac (𝕜 := K) ⊗ₜ (ghostFields (posLie K p q)).E j i := by
  rw [GhostFields.E, VertexAlgHom.map_prod, VertexAlgHom.map_prod]
  change prod (𝕜 := K) (-1) (complexExtTensor q Ψ ρ (complexIncl q Ψ ρ ((hookGhosts p q Ψ).φ (.inr j))))
    (complexExtTensor q Ψ ρ (complexIncl q Ψ ρ ((hookGhosts p q Ψ).φ (.inl i)))) = _
  rw [complexExtTensor_ghost, complexExtTensor_ghost, ← tensorInrHom_apply, ← tensorInrHom_apply,
    ← VertexAlgHom.map_prod]
  rfl

/-- A combination `m` of the letters of the complex is `m ⊗ 1` in the tensor product. -/
theorem complexExtTensor_letterMap (u : J →₀ K) :
    complexExtTensor q Ψ ρ (letterMap (complexRep q Ψ ρ) u) =
      letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) u ⊗ₜ vac (𝕜 := K) := by
  rw [letterMap, letterMap, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum,
    Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← TensorProduct.smul_tmul']
  exact congrArg _ (letterTensorHom_letter _ _ j)

/-- **A mode of a hatted current after the contraction with a functional of the ghosts.** If the functional
annihilates the images of the mode `(m)` of the bilinears `b_j₍₋₁₎c^i`, then the mode `(m)` of the hatted current
`Ê_x = E_x ± ∑ b c` acts after the contraction as the mode of the current `E_x` of the first factor. -/
theorem evalSnd_hat (lam : FreePairs K (posLie K p q).ghostPar →ₗ[K] K) {m : ℤ}
    (hlam : ∀ (j i : Pos I q) v, lam (prod (𝕜 := K) m ((ghostFields (posLie K p q)).E j i) v) = 0)
    (x : Row n I × Row n I) (w : ComplexExt q Ψ ρ) :
    evalSnd lam (complexExtTensor q Ψ ρ (prod (𝕜 := K) m (complexIncl q Ψ ρ (hat p q Ψ x)) w)) =
      prod (𝕜 := K) m (Voa.gen (glExtOPE Ψ ρ) (.inl x)) (evalSnd lam (complexExtTensor q Ψ ρ w)) := by
  -- the functional annihilates the mode of the bilinears
  have h : ∀ (j i : Pos I q) t, evalSnd lam (prod (𝕜 := K) m (tensorInrHom (𝕜 := K) (V := (glExtOPE Ψ ρ).Voa)
      ((ghostFields (posLie K p q)).E j i)) t) = 0 := fun j i t => by
    rw [evalSnd_prod_inr lam ((ghostFields (posLie K p q)).E_par j i),
      show lam ∘ₗ prod (𝕜 := K) m _ = 0 from LinearMap.ext (hlam j i), evalSnd, LinearMap.lTensor_zero,
      LinearMap.comp_zero, LinearMap.zero_apply, map_zero]
  rw [VertexAlgHom.map_prod, hat]
  simp only [map_add, map_smul, map_sum, complexExtTensor_hookCurr, complexExtTensor_E, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, ← tensorInlHom_apply, ← tensorInrHom_apply, evalSnd_prod_inl, h,
    smul_zero, Finset.sum_const_zero, add_zero]

/-- **The BRST operator without the character on the letters**: `Q₀ m = ∑_a c^a₍₋₁₎ (E_a m)`, the sum over the matrix
units `a ∈ 𝔪`. -/
theorem plainQ_letterMap (u : J →₀ K) : plainQ q Ψ ρ (letterMap (complexRep q Ψ ρ) u) =
    ∑ a : Pos I q, prod (𝕜 := K) (-1) ((complexExtGhosts q Ψ ρ).c a)
      (letterMap (complexRep q Ψ ρ) (ρ.op a.1 u)) := by
  have hK : ∀ (a : Pos I q) (m : ℕ), prod (𝕜 := K) (m : ℤ) ((plainExtMatter q Ψ ρ).K a)
      (letterMap (complexRep q Ψ ρ) u) = if m = 0 then letterMap (complexRep q Ψ ρ) (ρ.op a.1 u) else 0 :=
    fun a m => complexIncl_hookCurr_letterMap q Ψ ρ a.1 u m
  rw [plainQ, (plainExtMatter q Ψ ρ).Q_of_no_ghosts (fun a m => ghosts_letterMap q Ψ ρ (.inr a) u m)
    (fun a m => ghosts_letterMap q Ψ ρ (.inl a) u m) fun a m hm => by rw [hK, ite_eq_right (by omega)]]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 := hK a 0
  have h1 := hK a 1
  rw [Nat.cast_zero, ite_eq_left rfl] at h0
  rw [Nat.cast_one, ite_eq_right one_ne_zero] at h1
  rw [h0, h1, map_zero, add_zero]

/-! ### The coefficient of a ghost -/

/-- **The coefficient of the ghost `c^a₍₋₁₎`** in the algebra of the ghosts: `λ_a(v) = ε(b_a₍₀₎ v)`, where `ε` is the
vacuum expectation value. -/
def ghostCoeff (a : Pos I q) : FreePairs K (posLie K p q).ghostPar →ₗ[K] K :=
  voaVacExp (pairOPE_isLie (posLie K p q).ghostPar) ∘ₗ prod (𝕜 := K) 0 ((ghostFields (posLie K p q)).b a)

/-- `λ_a(c^d) = (-1)^{|a|} δ_{ad}`. -/
theorem ghostCoeff_c (a d : Pos I q) :
    ghostCoeff (K := K) q a ((ghostFields (posLie K p q)).c d) = if a = d then (posLie K p q).s d else 0 := by
  change voaVacExp _ (prod (𝕜 := K) 0 _ _) = _
  rw [counit_b_c, voaVacExp_vac, mul_one]

/-- **`λ_a` vanishes on the images of the creation modes of the bilinears** `b_j₍₋₁₎c^i`. -/
theorem ghostCoeff_E (a j i : Pos I q) {m : ℤ} (hm : m < 0) (v : FreePairs K (posLie K p q).ghostPar) :
    ghostCoeff (K := K) q a (prod (𝕜 := K) m ((ghostFields (posLie K p q)).E j i) v) = 0 :=
  counit_b_E (fun x _ v hm => (congrArg _ (Voa.prod_gen _ x _ v)).trans (voaVacExp_op _ x hm v)) a j i hm v

/-- **The sign `(-1)^{|c^a||m_j|}`** on the basis vectors `m_j` of the representation: the sign of the exchange of the
ghost `c^a` with the letter `m_j`. -/
def ghostSign (a : Pos I q) : (J →₀ K) →ₗ[K] (J →₀ K) :=
  Finsupp.linearCombination K fun j => Finsupp.single j (Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j))

omit [Algebra ℚ K] in
/-- The coordinates of `ghostSign`: the coordinate of `m_j` is multiplied by `(-1)^{|c^a||m_j|}`. -/
theorem ghostSign_apply (a : Pos I q) (u : J →₀ K) (j : J) :
    ghostSign q ρ a u j = Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j) * u j := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single i c =>
    rw [ghostSign, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp [mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), mul_zero, mul_zero]

omit [Algebra ℚ K] in
/-- The signs are invertible. -/
theorem ghostSign_injective (a : Pos I q) : Function.Injective (ghostSign q ρ a) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => Finsupp.ext fun j => ?_
  have h := congrArg (fun w => Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j) * w j) hu
  simp only [ghostSign_apply, Finsupp.zero_apply, mul_zero, ← mul_assoc, Parity.koszulSign_mul_self, one_mul] at h
  exact h

/-- **The ghost `c^a₍₋₁₎` applied to a combination of the letters**, after the contraction with the coefficient of
`c^d₍₋₁₎`: the result is zero for `d ≠ a`, and for `d = a` it is the combination with the signs of the exchange of
`c^a` with the letters, times `(-1)^{|a|}`. -/
theorem evalSnd_c_letterMap (a d : Pos I q) (w : J →₀ K) :
    evalSnd (ghostCoeff q d) (complexExtTensor q Ψ ρ (prod (𝕜 := K) (-1) ((complexExtGhosts q Ψ ρ).c a)
      (letterMap (complexRep q Ψ ρ) w))) =
        (if d = a then (posLie K p q).s a else 0) •
          letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) (ghostSign q ρ a w) := by
  have hc : complexExtTensor q Ψ ρ ((complexExtGhosts q Ψ ρ).c a) =
      vac (𝕜 := K) ⊗ₜ (ghostFields (posLie K p q)).c a := complexExtTensor_ghost q Ψ ρ (.inl a)
  rw [VertexAlgHom.map_prod, hc, complexExtTensor_letterMap]
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, smul_zero]
  | add u v hu hv => rw [map_add, TensorProduct.add_tmul, map_add, map_add, hu, hv, map_add, map_add, smul_add]
  | single j c =>
    have e1 : letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) (Finsupp.single j c) =
        c • letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) j := Finsupp.linearCombination_single _ _ _
    have e2 : ghostSign q ρ a (Finsupp.single j c) =
        c • Finsupp.single j (Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j)) :=
      Finsupp.linearCombination_single _ _ _
    have e3 : letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)
        (Finsupp.single j (Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j))) =
          Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j) •
            letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) j := Finsupp.linearCombination_single _ _ _
    -- the ghost passes the letter with the sign of the exchange
    rw [e1, e2, map_smul, e3, show (c • letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) j) ⊗ₜ
      vac (𝕜 := K) = c • (letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) j ⊗ₜ vac (𝕜 := K)) from
        (TensorProduct.smul_tmul' c _ _).symm, map_smul, map_smul,
      tensor_prod_vac_left_homog_tmul (-1) ((ghostFields (posLie K p q)).c_par a) (letterVec_homog _ j),
      prod_vac_neg_one, map_smul, evalSnd_tmul, ghostCoeff_c, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    change c * Parity.koszulSign K _ (ρ.par j) * _ = _
    ring

/-! ### The map `Φ_a` -/

/-- **The map `Φ_a`**: the BRST operator without the character, followed by the coefficient of the ghost `c^a₍₋₁₎` in
the second factor of the complex. It maps the affine algebra of `𝔭` with letters to the algebra of `𝔤𝔩(M+n|L)` with
letters. -/
def plainCoeff (a : Pos I q) : NegExt q Ψ ρ →ₗ[K] (glExtOPE Ψ ρ).Voa :=
  evalSnd (ghostCoeff q a) ∘ₗ (complexExtTensor q Ψ ρ).toLinearMap ∘ₗ plainQ q Ψ ρ ∘ₗ
    (toComplexExt q Ψ ρ).toLinearMap

/-- The image of a current of `𝔭` in the complex is the hatted current. -/
theorem toComplexExt_gen_inl (x : Neg I q) :
    toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x)) =
      complexIncl q Ψ ρ (hat p q Ψ x.1) := by
  rw [gen_inl, toComplexExt_negIncl, Closed.toComplex_neg]
  exact congrArg _ (ite_eq_left x.2)

/-- **`Φ_a` commutes with the creation modes of the currents of the columns**, up to the sign `(-1)^{|x|}`. -/
theorem plainCoeff_op (a : Pos I q) {x : Neg I q} (hx : deg q x.1 = 0) {m : ℤ} (hm : m < 0) (v : NegExt q Ψ ρ) :
    plainCoeff q Ψ ρ a (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v) =
      Parity.koszulSign K Parity.odd ((negOPE p q Ψ).par x) •
        Voa.op (glExtOPE Ψ ρ) (.inl x.1) m (plainCoeff q Ψ ρ a v) := by
  have hcol : col q x.1.1 = col q x.1.2 := by
    unfold deg at hx
    exact Fin.ext (by omega)
  have h1 : toComplexExt q Ψ ρ (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v) =
      prod (𝕜 := K) m (complexIncl q Ψ ρ (toComplex p q Ψ (neg p q Ψ x.1.1 x.1.2))) (toComplexExt q Ψ ρ v) := by
    rw [← Voa.prod_gen, VertexAlgHom.map_prod, gen_inl, toComplexExt_negIncl]
  have h2 : toComplex p q Ψ (neg p q Ψ x.1.1 x.1.2) = hat p q Ψ x.1 := by
    rw [Closed.toComplex_neg]
    exact ite_eq_left x.2
  -- `Q₀` passes the hatted current, and the bilinears of the ghosts drop out in the contraction
  change evalSnd (ghostCoeff q a) (complexExtTensor q Ψ ρ (plainQ q Ψ ρ (toComplexExt q Ψ ρ _))) = _
  rw [h1, plainQ_prod q Ψ ρ hcol, h2, map_smul, map_smul,
    evalSnd_hat q Ψ ρ (ghostCoeff q a) (fun j i v => ghostCoeff_E q a j i hm v), ← Voa.prod_gen]
  rfl

/-- **`Φ_a` on the letters**: `Φ_a(m) = (-1)^{|a|} E_a m`, with the signs `ghostSign` of the letters. -/
theorem plainCoeff_letterMap (a : Pos I q) (u : J →₀ K) :
    plainCoeff q Ψ ρ a (letterMap (negRep q Ψ ρ) u) =
      (posLie K p q).s a • letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)
        (ghostSign q ρ a (ρ.op a.1 u)) := by
  change evalSnd (ghostCoeff q a) (complexExtTensor q Ψ ρ (plainQ q Ψ ρ (toComplexExt q Ψ ρ _))) = _
  rw [toComplexExt_letterMap, plainQ_letterMap, map_sum, map_sum]
  simp only [evalSnd_c_letterMap, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The operator of a word of creation letters** in the algebra of `𝔤𝔩(M+n|L)` with the letters: the product of the
creation operators of the letters of the word. -/
def glWordOp (l : List ((Row n I × Row n I) × ℤ)) : Module.End K (glExtOPE Ψ ρ).Voa :=
  (l.map fun x => Voa.op (glExtOPE Ψ ρ) (.inl x.1) x.2).prod

omit [Algebra ℚ K] in
/-- The operator of a word of creation letters on the letter `m_i` is the word with the letter `m_i` at the end. -/
theorem glWordOp_letterVec (l : List ((Row n I × Row n I) × ℤ)) (i : J) :
    glWordOp Ψ ρ l (letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) i) =
      lword (glExtOPE Ψ ρ) (weylLetters l i) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [glWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← glWordOp, ih]
    rfl

/-- **The sign of a word of letters**: the product of the signs `(-1)^{|x|}` of its letters. -/
def columnWordSign (l : List (Neg I q × ℤ)) : K :=
  (l.map fun y => Parity.koszulSign K Parity.odd ((negOPE p q Ψ).par y.1)).prod

/-- **`Φ_a` on a word of creation letters of the currents of the columns**: `Φ_a(u v) = ± u Φ_a(v)`, with the
sign `columnWordSign` of the word. -/
theorem plainCoeff_negWordOp (a : Pos I q) {l : List (Neg I q × ℤ)} (hl : ∀ y ∈ l, deg q y.1.1 = 0 ∧ y.2 < 0)
    (v : NegExt q Ψ ρ) : plainCoeff q Ψ ρ a (negWordOp q Ψ ρ l v) =
      columnWordSign (p := p) q Ψ l • glWordOp Ψ ρ (l.map fun y => (y.1.1, y.2)) (plainCoeff q Ψ ρ a v) := by
  induction l with
  | nil => simp [negWordOp, glWordOp, columnWordSign]
  | cons y l ih =>
    obtain ⟨⟨h1, h2⟩, hl'⟩ := List.forall_mem_cons.mp hl
    rw [negWordOp_cons, plainCoeff_op q Ψ ρ a h1 h2, ih hl']
    simp only [glWordOp, columnWordSign, List.map_cons, List.prod_cons, mul_apply_eq_comp, map_smul, smul_smul]

/-! ### The letters of the twist -/

section Twist

variable (hq : (q : ℕ) = 0) {g : Fin n → ℕ}

/-- **The span `R₊M` of the images of the letters of the twist** `E_{u,r₀}₍₋ₘ₎`, `u ∈ I` even, `1 ≤ m ≤ g q`, in the
algebra of `𝔤𝔩(M+n|L)` with the letters. -/
def twistGlRange : Submodule K (glExtOPE Ψ ρ).Voa :=
  ⨆ j, LinearMap.range (Voa.op (glExtOPE Ψ ρ) (.inl (twistLetter (p := p) hq Ψ (g := g) j).1.1)
    (twistLetter hq Ψ j).2)

/-- The letters of the twist are currents of the first column. -/
theorem deg_twistLetter (j : Fin (twistData p q Ψ hq g).length) : deg q (twistLetter hq Ψ j).1.1 = 0 :=
  sub_self _

/-- **The contraction with `λ_a` maps `R₊C` into `R₊M`**: the hatted currents `Ê_{u,r₀}` act after the contraction by
their creation modes as the currents `E_{u,r₀}`. -/
theorem evalSnd_mem_twistGlRange (a : Pos I q) {z : ComplexExt q Ψ ρ}
    (hz : z ∈ twistComplexRange hq Ψ (g := g) ρ) :
    evalSnd (ghostCoeff q a) (complexExtTensor q Ψ ρ z) ∈ twistGlRange q Ψ ρ hq (g := g) := by
  refine Submodule.iSup_induction _ (motive := fun z => evalSnd (ghostCoeff q a) (complexExtTensor q Ψ ρ z) ∈
    twistGlRange q Ψ ρ hq (g := g)) hz ?_ (by rw [map_zero, map_zero]; exact zero_mem _)
    fun x y hx hy => by rw [map_add, map_add]; exact add_mem hx hy
  rintro j _ ⟨w, rfl⟩
  rw [toComplexExt_gen_inl, evalSnd_hat q Ψ ρ (ghostCoeff q a)
    (fun j' i v => ghostCoeff_E q a j' i (twistLetter_neg hq Ψ j) v), Voa.prod_gen]
  exact Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)

/-- **`Φ_a` maps `R₊V` into `R₊M`.** -/
theorem plainCoeff_mem_twistGlRange (a : Pos I q) {v : NegExt q Ψ ρ}
    (hv : v ∈ twistLetterRange hq Ψ (g := g) ρ) :
    plainCoeff q Ψ ρ a v ∈ twistGlRange q Ψ ρ hq (g := g) := by
  refine Submodule.iSup_induction _ (motive := fun v => plainCoeff q Ψ ρ a v ∈ twistGlRange q Ψ ρ hq (g := g))
    hv ?_ (by rw [map_zero]; exact zero_mem _) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
  rintro j _ ⟨w, rfl⟩
  rw [plainCoeff_op q Ψ ρ a (deg_twistLetter q Ψ hq j) (twistLetter_neg hq Ψ j)]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _))

end Twist

end Complex

end W1Infinity.BRST.Hook
