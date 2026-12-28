module

public import W1Infinity.BRST.Hook.BRSTCorner
public import W1Infinity.Boxes.Ideals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import W1Infinity.BRST.LineOperators.Relabel.HookRelabel
import W1Infinity.BRST.LineOperators.Weights.LineLevels
import W1Infinity.BRST.LineOperators.Relabel.MatterRelabel
import W1Infinity.Boxes.CornerTriality
import W1Infinity.Boxes.PlanePartitionModules
import W1Infinity.SymmetricForm

/-!
# The algebra `Y_{L,M,N}[Ψ]` as a quotient of `W_{1+∞}`

Let `K` be a field that contains `ℚ`, and let `Ψ ∈ K`. For all natural numbers `L`, `M`, `N` let `Y_{L,M,N}[Ψ]` be the
algebra `brstCorner L M N Ψ` of Gaiotto and Rapčák (arXiv:1703.00982), defined by Drinfeld–Sokolov and BRST reduction.
This file describes it as a quotient of the algebra `W_{1+∞}` with the parameters `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)`.

* `brstLevel L M N Ψ`: the level `ψ` of `W_{1+∞}` that belongs to the box `(L, M, N)`, that is `σ₃ψ + h = 0` for the
  weight `h = Lε₁ + Mε₂ + Nε₃` of this box (`brstLevel_spec`).
* `brstField L M N h0 h1 i`, `i = 0, 1, 2`: **the fields `J`, `T`, `V` of `Y_{L,M,N}[Ψ]`**, for `Ψ ≠ 0, 1`. They are the
  classes of explicit fields of the matter algebra. The three cases are those of the definition of the algebra. The
  field `T` is the conformal vector `brstVirasoro` (`brstField_one`).
* `brstHom hΨ L M N`: **the homomorphism from `W_{1+∞}` to `Y_{L,M,N}[Ψ]`**, for irrational `Ψ`, that is, if `Ψ` is not
  a rational number. It is the only homomorphism that maps the generators `J`, `T`, `V` to these fields
  (`brstHom_lowSpin`, `brstHom_unique`). It is surjective (`brstHom_surjective`), its kernel is the ideal of the box
  `(L, M, N)` (`ker_brstHom`), and it maps the stress tensor to the conformal vector (`brstHom_stress`).
* `exists_matterBRSTHom`, `exists_hookBRSTHom`, `exists_hookBRSTHom_one_sub`: the same statements for the BRST
  reductions with an arbitrary finite set of indices and, in the last two cases, with an arbitrary column. The fields
  are `matterBRSTField` for `N = M` and `hookBRSTField` for `N ≠ M`.

*Proof.* For `N ≥ M` the BRST reduction is isomorphic to a coset, the commutant of the currents of `𝔤𝔩(M|L)`, and the
coset is the quotient of `W_{1+∞}` by the ideal of the box (`exists_cosetHom_ker`, `Hook.exists_hookHom`). For `N < M`
the algebra is defined by the same reduction with `M` and `N` exchanged and with `1 - Ψ` in place of `Ψ`. So it is a
quotient of `W_{1+∞}` with the parameters `(1, Ψ - 1, -Ψ)`. These are the same three numbers in a different order, and
`W_{1+∞}` with its fields `J`, `T`, `V` does not depend on the order (`equivOfSigma`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Inf Hook

universe u

/-! ### The level -/

section Level

variable {K : Type*} [Field K]

/-- **The level of `Y_{L,M,N}[Ψ]`**, for `Ψ ≠ 0, 1`: the number `ψ = (L - MΨ + N(Ψ - 1))/(Ψ(Ψ - 1))`. For the
parameters `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)` it is the solution of `σ₃ψ + h = 0`, where `h = Lε₁ + Mε₂ + Nε₃` is the
weight of the box `(L, M, N)` (`brstLevel_spec`). -/
def brstLevel (L M N : ℕ) (Ψ : K) : K := (L - M * Ψ + N * (Ψ - 1)) / (Ψ * (Ψ - 1))

/-- The level of `Y_{L,M,N}[Ψ]` belongs to the box `(L, M, N)`: `σ₃ψ + h = 0`, where `h` is the weight of the box. -/
theorem brstLevel_spec {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (L M N : ℕ) :
    sigma₃ 1 (-Ψ) * brstLevel L M N Ψ + boxWeight 1 (-Ψ) ![L, M, N] = 0 := by
  have h2 := sub_ne_zero.mpr h1
  simp only [brstLevel, boxWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sigma₃, eps₃]
  field_simp
  ring

end Level

variable {K : Type u} [Field K] [Algebra ℚ K]

/-! ### The fields -/

section Fields

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity)

/-- The fields `J`, `T`, `V` of the coset for `N = M`, as elements of the coset. -/
def cosetField (Ψ : K) : Fin 3 → (cornerCoset p Ψ).carrier :=
  ![⟨cosetJ p Ψ, cosetJ_mem p⟩, ⟨cosetT p Ψ, cosetT_mem p⟩, ⟨cosetV p Ψ, cosetV_mem p⟩]

/-- **The fields `J`, `T`, `V` of the BRST reduction for `N = M`**: the classes of `v ⊗ 1 ⊗ 1`, where `v` is one of the
fields `cosetJ`, `cosetT`, `cosetV` of the matter algebra `V^Ψ(𝔤𝔩(M|L)) ⊗ Sb`. Here `p` are the parities of the indices
of `𝔤𝔩(M|L)`. -/
def matterBRSTField (Ψ : K) (i : Fin 3) : matterH0 p Ψ := matterCosetHom p Ψ Set.univ (cosetField p Ψ i)

/-- **The fields `J`, `T`, `V` of the BRST reduction for `N = M + n`** and `Ψ ≠ 0, 1`: the classes of `[v] ⊗ 1 ⊗ 1`,
where `[v]` is the class of the field `v = hookField p q Ψ i` in the Drinfeld–Sokolov reduction of `V^Ψ(𝔤𝔩(M+n|L))`.
Here `p` are the parities of the indices of `𝔤𝔩(M|L)`, and `q` is their column. -/
def hookBRSTField {n : ℕ} (q : Fin n) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (i : Fin 3) : hookBRSTH0 p q Ψ :=
  hookCosetHom p q Ψ Set.univ ⟨hookField p q Ψ i, hookField_mem p q h0 h1 i⟩

end Fields

/-- An element of a vertex algebra `B` is an element of every vertex algebra that is equal to `B`. This is needed
because the algebra `Y_{L,M,N}[Ψ]` is defined by a distinction of cases. -/
def BundledVertexAlgebra.elementOfEq {A B : BundledVertexAlgebra K} (e : A = B) (x : B.carrier) : A.carrier := e ▸ x

open BundledVertexAlgebra (elementOfEq virasoroOfEq)

/-- **The fields `J`, `T`, `V` of `Y_{L,M,N}[Ψ]`**, for `i = 0, 1, 2` and `Ψ ≠ 0, 1`. The three cases are those of the
definition `brstCorner` of the algebra:

* for `N > M` the fields of the BRST reduction for `𝔤𝔩(M|L)` and `Ψ`, with the column in the middle,
* for `N < M` the fields of the BRST reduction for `𝔤𝔩(N|L)` and `1 - Ψ`, with the column in the middle,
* for `N = M` the fields of the BRST reduction for `𝔤𝔩(N|L)` with the pairs `Sb`. -/
def brstField (L M N : ℕ) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (i : Fin 3) : (brstCorner L M N Ψ).carrier :=
  if h : M < N then elementOfEq (brstCorner_of_lt L h Ψ)
    (hookBRSTField (blockParity M L) (middleColumn (Nat.sub_pos_of_lt h)) h0 h1 i)
  else if h' : N < M then elementOfEq (brstCorner_of_gt L h' Ψ)
    (hookBRSTField (blockParity N L) (middleColumn (Nat.sub_pos_of_lt h')) (sub_ne_zero.mpr h1.symm)
      (fun e => h0 (sub_eq_self.mp e)) i)
  else elementOfEq (brstCorner_of_eq L (by omega) Ψ) (matterBRSTField (blockParity N L) Ψ i)

/-- The conformal vector of a vertex algebra that is equal to `B`. -/
private theorem virasoroOfEq_omega {A B : BundledVertexAlgebra K} (e : A = B) (v : VirasoroElement K B.carrier)
    {x : B.carrier} (h : x = v.omega) : elementOfEq e x = (virasoroOfEq e v).omega := by subst e; exact h

/-- **The field `T` is the conformal vector** `brstVirasoro` of `Y_{L,M,N}[Ψ]`. -/
theorem brstField_one (L M N : ℕ) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    brstField L M N h0 h1 1 = (brstVirasoro L M N h0 h1).omega := by
  unfold brstField brstVirasoro
  split_ifs with h h'
  · exact virasoroOfEq_omega _ _ (hookCosetHom_hookField_one _ _ h0 h1 Set.univ)
  · exact virasoroOfEq_omega _ _ (hookCosetHom_hookField_one _ _ (sub_ne_zero.mpr h1.symm)
      (fun e => h0 (sub_eq_self.mp e)) Set.univ)
  · exact virasoroOfEq_omega _ _ (matterCosetHom_cosetT _ h0 h1 Set.univ)

/-! ### The homomorphisms from `W_{1+∞}` to the BRST reductions -/

section Quotients

/-- **Quotients of `W_{1+∞}` with given fields.** The homomorphism `φ` from `W_{1+∞}` to the vertex algebra `C` maps
`J`, `T`, `V` to the elements `f`, it is surjective, and its kernel is the ideal of the box `N`. -/
private def IsQuotientHom {ε₁ ε₂ ψ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) (N : Box) {C : Type*} [AddCommGroup C]
    [Module K C] [VertexAlgebra K C] (f : Fin 3 → C) (φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) C) : Prop :=
  (∀ i, φ (W1Inf.lowSpin ε₁ ε₂ ψ i) = f i) ∧ Function.Surjective φ ∧ LinearMap.ker φ.toLinearMap = boxIdeal hε ψ N

/-- The composition with an isomorphism. -/
private theorem IsQuotientHom.comp {ε₁ ε₂ ψ : K} {hε : LinearIndependent ℚ ![ε₁, ε₂]} {N : Box} {C C' : Type*}
    [AddCommGroup C] [Module K C] [VertexAlgebra K C] [AddCommGroup C'] [Module K C'] [VertexAlgebra K C']
    {f : Fin 3 → C}
    {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) C} (h : IsQuotientHom hε N f φ) (χ : VertexAlgHom K C C')
    (hχ : Function.Bijective χ) : IsQuotientHom hε N (fun i => χ (f i)) (χ.comp φ) :=
  ⟨fun i => congrArg χ (h.1 i), hχ.2.comp h.2.1, by
    rw [← h.2.2]
    ext c
    exact (injective_iff_map_eq_zero' _).mp hχ.1 (φ c)⟩

/-- The exchange of `ε₂` and `ε₃`. -/
private theorem IsQuotientHom.exchange {Ψ ψ : K} {hε' : LinearIndependent ℚ ![(1 : K), -(1 - Ψ)]}
    (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) {L M N : ℕ} {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    {f : Fin 3 → C} {φ : VertexAlgHom K (W1Inf K 1 (-(1 - Ψ)) ψ) C} (h : IsQuotientHom hε' ![L, N, M] f φ) :
    ∃ φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) C, IsQuotientHom hε ![L, M, N] f φ' := by
  -- the parameters `(1, -Ψ)` and `(1, Ψ - 1)` have the same symmetric functions
  have h₂ : sigma₂ (1 : K) (-Ψ) = sigma₂ 1 (-(1 - Ψ)) := by unfold sigma₂ eps₃; ring
  have h₃ : sigma₃ (1 : K) (-Ψ) = sigma₃ 1 (-(1 - Ψ)) := by unfold sigma₃ eps₃; ring
  let τ := equivOfSigma ψ h₂ h₃
  have hτ : ∀ i, τ (W1Inf.lowSpin _ _ _ i) = W1Inf.lowSpin _ _ _ i := equivOfSigma_lowSpin _ h₂ h₃
  have hc := (isIdeal_boxIdeal_iff hε').mp (h.2.2 ▸ isIdeal_ker φ)
  refine ⟨φ.comp τ.hom, fun i => (congrArg φ (hτ i)).trans (h.1 i), h.2.1.comp τ.toLinearEquiv.surjective, ?_⟩
  refine (congrArg (Submodule.comap τ.hom.toLinearMap) h.2.2).trans
    (comap_boxIdeal_of_stress (b' := ![L, M, N]) hε' hε (hτ 1) hc ?_ ?_)
  · rw [h₃, ← hc]
    simp only [boxWeight, eps₃, Matrix.cons_val]
    ring
  · simp only [Matrix.cons_val]
    ring

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) {Ψ ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

/-- **The BRST reduction for `N = M` is a quotient of `W_{1+∞}`.** For irrational `Ψ` there is a surjective homomorphism
from `W_{1+∞}` for the parameters `(1, -Ψ)` to the BRST cohomology `matterH0 p Ψ` in the ghost number zero that maps
`J`, `T`, `V` to the fields `matterBRSTField`. Its kernel is the ideal of the box `(L, M, M)`. The number `ψ` is the
level of this box. -/
theorem exists_matterBRSTHom (hψ : ψ = brstLevel (oddCount p) (evenCount p) (evenCount p) Ψ) :
    ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (matterH0 p Ψ),
      (∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) = matterBRSTField p Ψ i) ∧ Function.Surjective φ ∧
        LinearMap.ker φ.toLinearMap =
          boxIdeal (linearIndependent_of_irrational hΨ) ψ ![oddCount p, evenCount p, evenCount p] := by
  have h0 := ne_zero_of_irrational hΨ
  have h1 := ne_one_of_irrational hΨ
  have hε := linearIndependent_of_irrational hΨ
  have hψ' : ψ = -(sdim K p) / (Ψ * (Ψ - 1)) := (eq_boxLevel hε (hψ ▸ brstLevel_spec h0 h1 _ _ _)).trans
    (eq_boxLevel hε (sigma₃_mul_level h0 h1 rfl)).symm
  obtain ⟨φ, ⟨hJ, hT, hV⟩, hk, hs⟩ := exists_cosetHom_ker p hΨ hε hψ'
  refine ⟨_, IsQuotientHom.comp (f := cosetField p Ψ) ⟨fun i => ?_, hs, hk⟩ (matterCosetHom p Ψ Set.univ)
    (gaugeHom_bijective (matterGraded p Ψ) hΨ _)⟩
  fin_cases i
  exacts [hJ, hT, hV]

variable {n : ℕ} (q : Fin n)

/-- **The BRST reduction for `N = M + n` is a quotient of `W_{1+∞}`.** For irrational `Ψ` there is a surjective
homomorphism from `W_{1+∞}` for the parameters `(1, -Ψ)` to the BRST cohomology `hookBRSTH0 p q Ψ` in the ghost number
zero that maps `J`, `T`, `V` to the fields `hookBRSTField`. Its kernel is the ideal of the box `(L, M, M + n)`. The
number `ψ` is the level of this box. -/
theorem exists_hookBRSTHom (hψ : ψ = brstLevel (oddCount p) (evenCount p) (evenCount p + n) Ψ) :
    ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p q Ψ),
      (∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) =
        hookBRSTField p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) ∧
        Function.Surjective φ ∧ LinearMap.ker φ.toLinearMap =
          boxIdeal (linearIndependent_of_irrational hΨ) ψ ![oddCount p, evenCount p, evenCount p + n] := by
  have h0 := ne_zero_of_irrational hΨ
  have h1 := ne_one_of_irrational hΨ
  have hε := linearIndependent_of_irrational hΨ
  have hψ' : ψ = hookLevel p n Ψ := (eq_boxLevel hε (hψ ▸ brstLevel_spec h0 h1 _ _ _)).trans
    (eq_boxLevel hε (sigma₃_mul_hookLevel p n h0 h1)).symm
  obtain ⟨φ, hφ, hk, hs⟩ := exists_hookHom p q hΨ hε hψ'
  have h : IsQuotientHom hε (hookBox p n) (fun i => (⟨_, hookField_mem p q h0 h1 i⟩ : (hookCoset p q Ψ).carrier)) φ :=
    ⟨fun i => Subtype.ext (hφ i), hs, hk⟩
  have h2 := h.comp (hookCosetEquiv p q hΨ).hom (hookCosetEquiv p q hΨ).toLinearEquiv.bijective
  exact ⟨_, h2⟩

/-- **The BRST reduction for `M = N + n` is a quotient of `W_{1+∞}`.** Here `p` are the parities of the indices of
`𝔤𝔩(N|L)`. For irrational `Ψ` there is a surjective homomorphism from `W_{1+∞}` for the parameters `(1, -Ψ)` to the BRST
cohomology `hookBRSTH0 p q (1 - Ψ)` in the ghost number zero that maps `J`, `T`, `V` to the fields `hookBRSTField`. Its
kernel is the ideal of the box `(L, N + n, N)`. The number `ψ` is the level of this box. -/
theorem exists_hookBRSTHom_one_sub (hψ : ψ = brstLevel (oddCount p) (evenCount p + n) (evenCount p) Ψ) :
    ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p q (1 - Ψ)),
      (∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) = hookBRSTField p q (ne_zero_of_irrational (one_sub_irrational hΨ))
        (ne_one_of_irrational (one_sub_irrational hΨ)) i) ∧
        Function.Surjective φ ∧ LinearMap.ker φ.toLinearMap =
          boxIdeal (linearIndependent_of_irrational hΨ) ψ ![oddCount p, evenCount p + n, evenCount p] := by
  have h0 := ne_zero_of_irrational hΨ
  have h1 := ne_one_of_irrational hΨ
  have h2 := sub_ne_zero.mpr h1
  -- the level does not change under the exchange of `ε₂` and `ε₃`
  obtain ⟨φ, hφ⟩ := exists_hookBRSTHom p (one_sub_irrational hΨ) q (ψ := ψ) (by
    have h3 := sub_ne_zero.mpr h1.symm
    rw [hψ, brstLevel, brstLevel, show 1 - Ψ - 1 = -Ψ by ring]
    field_simp
    ring)
  exact IsQuotientHom.exchange (linearIndependent_of_irrational hΨ) hφ

end Quotients

/-! ### The homomorphism from `W_{1+∞}` to `Y_{L,M,N}[Ψ]` -/

section Hom

variable {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

/-- A vertex algebra can be replaced by an equal one. -/
private theorem exists_hom_elementOfEq {ε₁ ε₂ ψ : K} {hε : LinearIndependent ℚ ![ε₁, ε₂]} {N N' : Box} (hN : N' = N)
    {A B : BundledVertexAlgebra K} (e : A = B) {f : Fin 3 → B.carrier}
    (h : ∃ φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) B.carrier, (∀ i, φ (W1Inf.lowSpin ε₁ ε₂ ψ i) = f i) ∧
      Function.Surjective φ ∧ LinearMap.ker φ.toLinearMap = boxIdeal hε ψ N') :
    ∃ φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A.carrier, (∀ i, φ (W1Inf.lowSpin ε₁ ε₂ ψ i) = elementOfEq e (f i)) ∧
      Function.Surjective φ ∧ LinearMap.ker φ.toLinearMap = boxIdeal hε ψ N := by
  subst e hN; exact h

/-- **The algebra `Y_{L,M,N}[Ψ]` is a quotient of `W_{1+∞}`.** For irrational `Ψ` and all `L`, `M`, `N` there is a
surjective homomorphism from `W_{1+∞}` for the parameters `(1, -Ψ)` to `Y_{L,M,N}[Ψ]`, defined by Drinfeld–Sokolov and
BRST reduction, that maps `J`, `T`, `V` to the fields `brstField`. Its kernel is the ideal of the box `(L, M, N)`. -/
theorem exists_brstHom (L M N : ℕ) :
    ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ)) (brstCorner L M N Ψ).carrier,
      (∀ i, φ (W1Inf.lowSpin 1 (-Ψ) _ i) =
        brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) ∧ Function.Surjective φ ∧
        LinearMap.ker φ.toLinearMap = boxIdeal (linearIndependent_of_irrational hΨ) _ ![L, M, N] := by
  unfold brstField
  rcases lt_trichotomy M N with h | rfl | h
  · simp only [dite_eq_left h]
    refine exists_hom_elementOfEq ?_ _ (exists_hookBRSTHom (blockParity M L) hΨ _ ?_)
    all_goals rw [evenCount_blockParity, oddCount_blockParity, Nat.add_sub_cancel' h.le]
  · simp only [dite_eq_right (lt_irrefl M)]
    refine exists_hom_elementOfEq ?_ _ (exists_matterBRSTHom (blockParity M L) hΨ ?_)
    all_goals rw [evenCount_blockParity, oddCount_blockParity]
  · simp only [dite_eq_right h.not_gt, dite_eq_left h]
    refine exists_hom_elementOfEq ?_ _ (exists_hookBRSTHom_one_sub (blockParity N L) hΨ _ ?_)
    all_goals rw [evenCount_blockParity, oddCount_blockParity, Nat.add_sub_cancel' h.le]

/-- **The homomorphism from `W_{1+∞}` to `Y_{L,M,N}[Ψ]`**, for irrational `Ψ`. The parameters of `W_{1+∞}` are
`(1, -Ψ)`, and the level is the one of the box `(L, M, N)`. It is the only homomorphism that maps `J`, `T`, `V` to the
fields `brstField` (`brstHom_lowSpin`, `brstHom_unique`). -/
def brstHom (L M N : ℕ) : VertexAlgHom K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ)) (brstCorner L M N Ψ).carrier :=
  (exists_brstHom hΨ L M N).choose

variable (L M N : ℕ)

/-- The homomorphism `brstHom` maps `J`, `T`, `V` to the fields `J`, `T`, `V` of `Y_{L,M,N}[Ψ]`. -/
theorem brstHom_lowSpin (i : Fin 3) : brstHom hΨ L M N (W1Inf.lowSpin 1 (-Ψ) _ i) =
    brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i :=
  (exists_brstHom hΨ L M N).choose_spec.1 i

variable {L M N} in
/-- **Uniqueness.** There is only one homomorphism from `W_{1+∞}` to `Y_{L,M,N}[Ψ]` that maps `J`, `T`, `V` to the
fields `brstField`. -/
theorem brstHom_unique {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ)) (brstCorner L M N Ψ).carrier}
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) _ i) =
      brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) : φ = brstHom hΨ L M N :=
  hom_ext_lowSpin fun i => (hφ i).trans (brstHom_lowSpin hΨ L M N i).symm

/-- **The homomorphism `brstHom` is surjective**: the fields `J`, `T`, `V` generate `Y_{L,M,N}[Ψ]`. -/
theorem brstHom_surjective : Function.Surjective (brstHom hΨ L M N) := (exists_brstHom hΨ L M N).choose_spec.2.1

/-- **The kernel of `brstHom` is the ideal of the box `(L, M, N)`.** -/
theorem ker_brstHom : LinearMap.ker (brstHom hΨ L M N).toLinearMap =
    boxIdeal (linearIndependent_of_irrational hΨ) (brstLevel L M N Ψ) ![L, M, N] :=
  (exists_brstHom hΨ L M N).choose_spec.2.2

/-- **The homomorphism `brstHom` maps the stress tensor to the conformal vector** `brstVirasoro` of `Y_{L,M,N}[Ψ]`. -/
theorem brstHom_stress : brstHom hΨ L M N (stress 1 (-Ψ) _) =
    (brstVirasoro L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)).omega :=
  (brstHom_lowSpin hΨ L M N 1).trans (brstField_one L M N _ _)

end Hom

end W1Infinity.BRST
