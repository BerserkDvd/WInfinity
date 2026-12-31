module

public import W1Infinity.Correlators.Family
public import VertexAlgebraTools.Correlators.FieldFamilies
public import VertexAlgebraTools.Correlators.TensorProducts
public import VertexAlgebraTools.Correlators.Wick
public import VertexAlgebraTools.FreeBosons.Decoupling

/-!
# Correlators after adding a boson

Let `a` be a current of invertible level `κ` in a vertex algebra, and let `U₀, U₁, …` be fields that commute with `a`.
If the functional `ε` in the correlators vanishes on the image of the creation modes of `a`, then the correlators of

`U'_s = U_s - q ∂U_{s-1} + (a U_{s-1})`, where `U_{-1} = 0`,

are obtained from those of the `U_s` by composition with the Miura operator of one boson,
`∑ ∏ κ/(xᵢ-xⱼ)² ∏ (-q ∂ₖ)` (`cor_addBoson`). This is one step of the Miura transformation.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct
open Ser

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V]
  [VertexAlgebra R V] (ε : V →ₗ[R] R)

/-! ### Factorization -/

section Factor

variable {ε} {a : V} {κ : Rˣ} (h : IsCurrent (R := R) a (κ : R))
  (hε : ∀ (r : ℕ) (v : V), ε (prod (𝕜 := R) (-1 - (r : ℤ)) a v) = 0)

include hε in
/-- A functional that vanishes on the image of the creation modes of `a` factorizes on `H(κ) ⊗ Com(a)`. -/
theorem functional_decouplingHom (x : FreeBosons R 1 (κ : R))
    (c : (commutantOf R a).carrier) :
    ε (decouplingHom h (x ⊗ₜ c)) = FreeBosons.counit x * ε c.1 := by
  have hx : x ∈ allWords R (fun i : Fin 1 => FreeBosons.J (κ := (κ : R)) i) :=
    allWords_J (κ : R) ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, zero_mul]
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add, add_mul]
  | smul r x _ hx =>
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    cases l with
    | nil =>
      rw [modeWord_nil, decouplingHom_vac_tmul, FreeBosons.vac_eq,
        FreeBosons.counit_vac, one_mul]
    | cons p l =>
      obtain ⟨i, r⟩ := p
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [modeWord_cons, counit_create, zero_mul, ← prod_tmul_vac_left, VertexAlgHom.map_prod]
      have e : decouplingHom h (FreeBosons.J (κ := (κ : R)) (0 : Fin 1) ⊗ₜ[R]
          vac (𝕜 := R)) = a := by
        rw [decouplingHom_tmul, heisenbergHom_J]; exact prod_neg_one_vac _
      rw [e, hε]

include h hε in
/-- **Factorization of correlators** of `a` and fields commuting with `a`, if `ε(a₍₋₁₋ᵣ₎v) = 0` for all `v`, `r ≥ 0`. -/
theorem cor_factor {n : ℕ} (χ : Fin n → Bool) (y : Fin n → V)
    (hy : ∀ i, y i ∈ (commutantOf R a).carrier) :
    cor ε (fun i => prod (𝕜 := R) (-1) (insertCurrent R a χ i) (y i)) (vac (𝕜 := R)) =
      haf (fun i j => const R n κ * invSq i j) χ * cor ε y (vac (𝕜 := R)) := by
  let y' : Fin n → (commutantOf R a).carrier := fun i => ⟨y i, hy i⟩
  let Φ := decouplingHom h
  -- the insertions as images of pure tensors
  have e1 : ∀ i, Φ (insertCurrent R (FreeBosons.J (κ := (κ : R)) 0) χ i ⊗ₜ y' i) =
      prod (𝕜 := R) (-1) (insertCurrent R a χ i) (y i) := fun i => by
    have e2 : heisenbergHom h (insertCurrent R (FreeBosons.J (κ := (κ : R)) 0) χ i) = insertCurrent R a χ i := by
      unfold insertCurrent
      split
      · exact heisenbergHom_J h 0
      · exact VertexAlgHom.map_vac _
    refine (decouplingHom_tmul h _ _).trans ?_
    rw [e2]
  have e3 : Φ (vac (𝕜 := R) ⊗ₜ vac (𝕜 := R)) = vac (𝕜 := R) := VertexAlgHom.map_vac Φ
  let ε' : (commutantOf R a).carrier →ₗ[R] R := ε ∘ₗ (commutantOf R a).carrier.subtype
  have h2 := cor_hom Φ (ε := ε ∘ₗ Φ.toLinearMap) (ε' := ε) (fun _ => rfl)
    (fun i => insertCurrent R (FreeBosons.J (κ := (κ : R)) 0) χ i ⊗ₜ y' i)
    (vac (𝕜 := R) ⊗ₜ vac (𝕜 := R))
  rw [e3] at h2
  have h3 := cor_tensor (ε₁ := FreeBosons.counit) (ε₂ := ε') (ε := ε ∘ₗ Φ.toLinearMap)
    (functional_decouplingHom h hε) (insertCurrent R (FreeBosons.J (κ := (κ : R)) 0) χ) y'
    (vac (𝕜 := R)) (vac (𝕜 := R))
  have h4 := cor_current (boson_current (κ : R) (0 : Fin 1)) (ε := FreeBosons.counit)
    (counit_create 0) (by rw [FreeBosons.vac_eq, FreeBosons.counit_vac]) χ
  have h5 : cor ε' y' (vac (𝕜 := R)) = cor ε y (vac (𝕜 := R)) :=
    (cor_hom (commutantOf R a).valHom (ε := ε') (ε' := ε) (fun _ => rfl) y' (vac (𝕜 := R))).symm
  rw [← h4, ← h5, ← h3, ← h2]
  exact congrArg (fun b => cor ε b (vac (𝕜 := R))) (funext fun i => (e1 i).symm)

end Factor

/-! ### Families of fields -/

section Steps

variable {ε} in
/-- **Adding a boson.** If `ε` vanishes on the image of the creation modes of `a` and the `U_s` commute with `a`, the
correlators of `(a U_{s-1}) + U_s - q ∂U_{s-1}` are those of `U_s` composed with the Miura operator of one boson. -/
theorem cor_addBoson {a : V} {κ : Rˣ} (h : IsCurrent (R := R) a (κ : R))
    (hε : ∀ (r : ℕ) (v : V), ε (prod (𝕜 := R) (-1 - (r : ℤ)) a v) = 0) {U : ℕ → V}
    (hU : ∀ s, U s ∈ (commutantOf R a).carrier) {p : R} (hp : (κ : R) = -p) (q : R) {n : ℕ}
    (s : Fin n → ℕ) :
    corFam ε (fun _ s => prod (𝕜 := R) (-1) a (prependZero U s) + (U s - q • T (𝕜 := R) (prependZero U s))) s =
      wickOp D invSq (const R n p) (const R n q) (corFam ε fun _ => U) s := by
  have hshift : ∀ s, prependZero U s ∈ (commutantOf R a).carrier := fun s => by
    cases s with
    | zero => exact zero_mem _
    | succ s => exact hU s
  have hmod : ∀ (b : Bool) (s : ℕ), modSeq R q b U s ∈ (commutantOf R a).carrier := fun b s => by
    unfold modSeq
    split
    · exact hshift s
    · exact sub_mem (hU s) (Submodule.smul_mem _ _ ((commutantOf R a).T_mem' (hshift s)))
  rw [wickOp_apply]
  refine (cor_add ε (fun i => U (s i) - q • T (𝕜 := R) (prependZero U (s i)))
    (fun i => prod (𝕜 := R) (-1) a (prependZero U (s i))) _).trans ?_
  refine Finset.sum_congr rfl fun χ _ => ?_
  have e1 : (fun i => if χ i then prod (𝕜 := R) (-1) a (prependZero U (s i)) else
      U (s i) - q • T (𝕜 := R) (prependZero U (s i))) =
      fun i => prod (𝕜 := R) (-1) (insertCurrent R a χ i) (modSeq R q (χ i) U (s i)) := by
    funext i
    unfold insertCurrent modSeq
    split
    · rfl
    · rw [vac_neg_one]
  rw [e1, cor_factor h hε χ _ fun i => hmod (χ i) (s i),
    firstOrderSteps_corFam_all ε q χ (fun _ => U) _ (List.nodup_finRange n)]
  have e2 : (fun i j => const R n κ * (invSq i j : Ser R n)) =
      fun i j => -const R n p * invSq i j := by rw [hp, map_neg]
  rw [e2]
  congr 1
  unfold corFam
  refine congrArg (fun b => cor ε b (vac (𝕜 := R))) (funext fun i => ?_)
  change _ = (if i ∈ List.finRange n then modSeq R q (χ i) U else U) (s i)
  rw [ite_eq_left (List.mem_finRange i)]

end Steps

end W1Infinity
