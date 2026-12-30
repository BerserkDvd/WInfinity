module

public import VertexAlgebraTools.WeylModules.UniversalProperty
public import VertexAlgebraTools.OperatorProducts.EvenGenerators
public import VertexAlgebraTools.Modules.FieldsFromVectors
public import VertexAlgebraTools.Series.VacuumChannel

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Primary fields and induced modules

Let `D` be a list of linear operator products of even fields `a ∈ G` (`LinearOPE`), for example the currents of a Lie
algebra, and let `Voa D` be its vertex algebra. The zero modes `a₍₀₎` of the generators form a Lie algebra. Let `σ` be a
representation of this Lie algebra on the space with the basis `f ∈ F` (`LetterRep`). We write `a·f` for the image of a
basis vector, and we extend the index `f` of a family of vectors linearly.

**Primary fields.** Let `M` and `N` be modules over `Voa D`. A family of series `φ_f(x) = x^s ∑ᵢ φ_{f,i} xⁱ`, whose
coefficients are linear maps `φ_{f,i} : M → N`, is primary of the type `σ` (`IsPrimaryField`) if

`[a₍ₙ₎, φ_f(x)] = xⁿ φ_{a·f}(x)`   for all generators `a` and all integers `n`.

* **Fields that start from an induced module** (`exists_isPrimaryField`, `IsPrimaryField.ext_of_weylVec`). Let `D`
  satisfy the Jacobi identity. The module that is induced from a representation `ρ` with the basis `m_j` is the Weyl
  module `weyl ρ` of `VertexAlgebraTools.WeylModules.Definition`; here it is a module over the vertex algebra `Voa D`
  (`weylVertexModule`). A primary field from `weyl ρ` to `N` is the same as a family of series
  `u_{j,f}(x) = φ_f(x)m_j` with coefficients in `N` and

  `a₍ₙ₎u_{j,f}(x) = xⁿ u_{j,a·f}(x) + δ_{n,0} u_{a·j,f}(x)`   for `n ≥ 0`.
* **Fields that start from the vacuum module** (`isPrimaryField_fieldOfVector`). Let `E` be an operator on a module with
  `[E, a₍ₙ₎] = -n a₍ₙ₋₁₎`, and let `w_f` be vectors with `a₍ₙ₎w_f = 0` for `n > 0` and `a₍₀₎w_f = w_{a·f}`. Then the
  fields `φ_f(x)b = e^{xE} Y(b, -x)w_f`, `b ∈ Voa D`, of `VertexAlgebraTools.Modules.FieldsFromVectors` are primary.
* **Translations** (`IsPrimaryField.translation`). Let `P`, `P'` be operators on `M` and `N` with
  `[P, a₍ₙ₎] = -n e a₍ₙ₋₁₎`. If `φ` is primary, then `P'φ_f(x) - φ_f(x)P - e ∂φ_f(x)` is primary of the same type. So
  the covariance of a field under translations can be checked on vectors that generate the module.
* **The channel of the vacuum** (`IsPrimaryField.exists_isVacuumChannel`). Consider two primary fields
  `φ_f(x) : M → Voa D` and `χ_g(x') : Voa D → M`, on which translations act by derivatives. Suppose that
  `χ_g(x')|0⟩ = w_g + O(x')` and `φ_f(x)w_g = x^s (t_{fg}|0⟩ + O(x))`, with numbers `t_{fg}` that are invariant,
  `t_{a·f,g} + t_{f,a·g} = 0`. Then on the whole vacuum module

  `φ_f(x)χ_g(x') = (x - x')^s (t_{fg} + O(x - x'))`.

*Proofs.* On columns of series `∑ᵢ ψ_{f,i} xⁱ` with coefficients in `N` the operators `a₍ₙ₎ - xⁿ a` satisfy the
commutation relations of the modes (`seriesMode_satisfies`). By the universal property of the induced module
(`exists_weylMap`), which needs no condition for large `n`, there is a map from the induced module to these columns, and
this is the field. For the last statement, the vectors of `Voa D` on which the product has the required form are
preserved by all modes `a₍ₙ₎`, because the matrix `t` is invariant. So it is enough to consider the vacuum. There the
series `F(x, x') = (x - x')^{-s} φ_f(x)χ_g(x')|0⟩` satisfies `(∂ₓ + ∂ₓ')F = TF` with the translation operator `T`, and
its coefficient of `x'^0` contains no negative powers of `x`. It follows by induction that no negative powers occur at
all (`hasRegularPart_of_translation`). For `x' = x` one obtains a series `S(x)` with `∂S = TS` and `S(0) = t_{fg}|0⟩`,
so it is constant (`taylorCoeff_of_translation`). These two statements on series are in
`VertexAlgebraTools.Series.VacuumChannel`.

*Sources.* Primary fields of affine Lie algebras and their commutators with the currents: V. G. Knizhnik and
A. B. Zamolodchikov, *Current algebra and Wess-Zumino model in two dimensions*, Nucl. Phys. B 247 (1984), 83–103; see
also M. B. Halpern, E. Kiritsis, N. A. Obers and K. Clubok, arXiv:hep-th/9501144v2, (1.1.5) and (1.1.8). Primary fields
are homomorphisms from the tensor product with a loop module, see H. Li, arXiv:q-alg/9706012v1, Proposition 4.15, and
for positive integral levels they are parts of intertwining operators, Proposition 4.13 there, after A. Tsuchiya and
Y. Kanie, Adv. Stud. Pure Math. 16 (1988), 297–372. For the products of intertwining operators under conditions on the
category of modules see Y.-Z. Huang, arXiv:math/0206206v3, Section 3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE FormalCalculus

variable {R G J F M N : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} [IsEven D] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-! ### The modes of the generators on a module -/

section Modes

variable [VertexModule R D.Voa M]

variable (M) in
/-- The mode `a₍ₙ₎` of a generator `a` on a module over `Voa D`. -/
abbrev genMode (a : G) (n : ℤ) : Module.End R M := VertexModule.act (R := R) n (Voa.gen D a)

/-- **The commutators of the modes of the generators** on a module over `Voa D`:
`a₍ₘ₎b₍ₙ₎v = b₍ₙ₎a₍ₘ₎v + (a₍₀₎b)₍ₘ₊ₙ₎v + m (a₍₁₎b)₍ₘ₊ₙ₋₁₎v`. -/
theorem genMode_comm (a b : G) (m n : ℤ) (v : M) : genMode (D := D) M a m (genMode (D := D) M b n v) =
    genMode (D := D) M b n (genMode (D := D) M a m v) +
      Finsupp.linearCombination R (fun c => genMode (D := D) M c (m + n) v) (D.lin a b) + D.const a b m n • v := by
  have hO := gen_hasOPE D
  have hv : ∀ (k : ℤ) (r : R), r • VertexModule.act (R := R) k (vac (𝕜 := R) (V := D.Voa)) v =
      (if k = -1 then r else 0) • v := fun k r => by
    split_ifs with hk
    · rw [hk, VertexModule.vac_neg_one]
    · rw [VertexModule.vac_ne k v hk, smul_zero, zero_smul]
  have h1 : VertexModule.act (R := R) (m + n) (Finsupp.linearCombination R (Voa.gen D) (D.lin a b)) v =
      Finsupp.linearCombination R (fun c => genMode (D := D) M c (m + n) v) (D.lin a b) :=
    map_linComb ((VertexModule.act (R := R) (V := D.Voa) (m + n)).flip v) _ _
  rw [VertexModule.comm_formula, finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [hO.ge_two a b j (by omega), map_zero, LinearMap.zero_apply, smul_zero], Finset.sum_range_succ,
    Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, hO.zero, hO.one, genChoose_zero_right, genChoose_one_right,
    one_smul, sub_zero, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    h1, hv, smul_smul, hv, const, add_smul]
  simp only [show m + n - 1 = -1 ↔ m + n = 0 by omega, add_assoc]

end Modes

/-! ### Induced modules -/

section Induced

variable (ρ : LetterRep D J)

/-- **The induced module** (the Weyl module) `weyl ρ` as a module over the vertex algebra `Voa D`. -/
@[reducible] def weylVertexModule : VertexModule R D.Voa (weyl ρ) :=
  ((VertexSuperModule.ofHom (extendHom ρ)).ofSubmodule fun n a _ hv => prod_mem_weyl ρ a n hv).toVertexModule

attribute [local instance] weylVertexModule

/-- The basis vector `m_j` of the representation as an element of the induced module. -/
def weylVec (j : J) : weyl ρ := ⟨letterVec ρ j, letterVec_mem_weyl ρ j⟩

/-- The modes of the generators on the induced module. -/
theorem coe_genMode (a : G) (n : ℤ) (v : weyl ρ) :
    (genMode (D := D) (weyl ρ) a n v : (D.extend ρ).Voa) = Voa.op (D.extend ρ) (.inl a) n v := by
  change prod (𝕜 := R) n (extendHom ρ (Voa.gen D a)) (v : (D.extend ρ).Voa) = _
  rw [extendHom_gen, Voa.prod_gen]

/-- The positive modes of the generators annihilate the vectors `m_j`. -/
theorem genMode_weylVec_pos (a : G) (j : J) {n : ℤ} (hn : 0 < n) : genMode (D := D) (weyl ρ) a n (weylVec ρ j) = 0 :=
  Subtype.ext ((coe_genMode ρ a n _).trans (op_letterVec_pos ρ a j hn))

/-- The zero modes of the generators act on the vectors `m_j` by the representation. -/
theorem genMode_weylVec_zero (a : G) (j : J) : genMode (D := D) (weyl ρ) a 0 (weylVec ρ j) =
    Finsupp.linearCombination R (weylVec ρ) (ρ.act a j) :=
  Subtype.ext ((coe_genMode ρ a 0 _).trans ((op_letterVec_zero ρ a j).trans
    (map_linComb (weyl ρ).subtype (weylVec ρ) (ρ.act a j)).symm))

/-- **The vectors `m_j` generate the induced module**: a subspace that contains them and is stable under the modes
`a₍ₘ₎`, `m < 0`, of the generators is the whole module. -/
theorem weyl_eq_top {S : Submodule R (weyl ρ)} (h0 : ∀ j, weylVec ρ j ∈ S)
    (hS : ∀ a (m : ℤ), m < 0 → ∀ v ∈ S, genMode (D := D) (weyl ρ) a m v ∈ S) : S = ⊤ := by
  have h1 : weyl ρ ≤ S.map (weyl ρ).subtype := by
    refine weyl_le ρ (fun j => ⟨_, h0 j, rfl⟩) ?_
    rintro a m _ hm ⟨v, hv, rfl⟩
    exact ⟨_, hS a m hm v hv, coe_genMode ρ a m v⟩
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨w, hw, e⟩ := h1 v.2
  rwa [← Subtype.ext e]

/-- **The universal property of the induced module.** Let the operators `t a m` on a space `N` satisfy the relations of
the modes `a₍ₘ₎` of the generators, with the number one in the place of the vacuum. No condition for large `m` is
required, so `N` can be a space of series. Let `u_j` be vectors of `N` on which the operators `t a 0` act by the
representation `ρ`, and which the operators `t a m`, `m > 0`, annihilate. Then there is a linear map on the induced
module that maps `m_j` to `u_j` and commutes with all modes of the generators. -/
theorem exists_weylMap (h : IsLie D) {t : G → ℤ → Module.End R N} (ht : ModeAlg.Satisfies D t) {u : J → N}
    (h0 : ∀ a j, t a 0 (u j) = Finsupp.linearCombination R u (ρ.act a j))
    (h1 : ∀ a j (m : ℤ), 0 < m → t a m (u j) = 0) :
    ∃ L : weyl ρ →ₗ[R] N, (∀ j, L (weylVec ρ j) = u j) ∧
      ∀ a m v, L (genMode (D := D) (weyl ρ) a m v) = t a m (L v) := by
  have ht' : ∀ a b m n (v : N), t a m (t b n v) = t b n (t a m v) +
      Finsupp.linearCombination R (fun c => t c (m + n) v) (D.lin a b) + D.const a b m n • v := fun a b m n v => by
    have e1 := LinearMap.congr_fun (ht a b m n) v
    have e2 := map_linComb (LinearMap.applyₗ (R := R) v) (fun c => t c (m + n)) (D.lin a b)
    simp only [LinearMap.applyₗ_apply_apply] at e2
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, e2] at e1
    rw [e1, show Parity.koszulSign R (D.par a) (D.par b) = 1 from sg_eq_one a b, one_smul]
  obtain ⟨L, h2, h3⟩ := exists_weylLift_creation h ρ (t := t) (fun a b m n hm hn v => by
    rw [ht', D.const_eq_zero_of_neg a b hm hn, zero_smul, add_zero, sg_eq_one, one_smul]) u
  have h3' : ∀ a (m : ℤ) (v : weyl ρ), m < 0 → L (genMode (D := D) (weyl ρ) a m v : weyl ρ) = t a m (L v) :=
    fun a m v hm => by rw [coe_genMode, h3 a m _ hm]
  refine ⟨L ∘ₗ (weyl ρ).subtype, h2, ?_⟩
  -- all modes, by induction over the creation modes
  let S : Submodule R (weyl ρ) :=
    { carrier := {v | ∀ a m, L (genMode (D := D) (weyl ρ) a m v : weyl ρ) = t a m (L v)}
      add_mem' := fun {v w} hv hw a m => by
        rw [map_add, Submodule.coe_add, map_add, hv a m, hw a m, Submodule.coe_add, map_add, map_add]
      zero_mem' := fun a m => by rw [map_zero, Submodule.coe_zero, map_zero, map_zero]
      smul_mem' := fun c v hv a m => by
        rw [map_smul, Submodule.coe_smul, map_smul, hv a m, Submodule.coe_smul, map_smul, map_smul] }
  have hS : S = ⊤ := by
    refine weyl_eq_top ρ (fun j a m => ?_) fun b m hm v hv a n => ?_
    · rcases lt_trichotomy m 0 with hm | rfl | hm
      · exact h3' a m _ hm
      · rw [genMode_weylVec_zero]
        refine ((map_linComb (L ∘ₗ (weyl ρ).subtype) (weylVec ρ) (ρ.act a j)).trans ?_).trans
          ((h0 a j).symm.trans (congrArg _ (h2 j).symm))
        exact congrArg (fun F => Finsupp.linearCombination R F (ρ.act a j)) (funext h2)
      · rw [genMode_weylVec_pos ρ a j hm]
        exact (map_zero L).trans ((h1 a j m hm).symm.trans (congrArg _ (h2 j).symm))
    · rw [genMode_comm, h3' b m v hm, ht', Submodule.coe_add, Submodule.coe_add, map_add, map_add, h3' b m _ hm, hv a n,
        Submodule.coe_smul, map_smul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
      refine (map_linComb (L ∘ₗ (weyl ρ).subtype) _ (D.lin a b)).trans ?_
      exact congrArg (fun F => Finsupp.linearCombination R F (D.lin a b)) (funext fun c => hv c _)
  exact fun a m v => (hS ▸ Submodule.mem_top : v ∈ S) a m

end Induced

/-! ### Primary fields -/

section Primary

variable [VertexModule R D.Voa M] [VertexModule R D.Voa N]

/-- **Primary fields.** Let `σ` be a representation of the zero modes of the generators with the basis `f ∈ F`. A family
of series `φ_f(x) = x^s ∑ᵢ φ_{f,i} xⁱ` of operators between two modules is primary of the type `σ`, if
`[a₍ₙ₎, φ_f(x)] = xⁿ φ_{a·f}(x)` for all generators `a` and all integers `n`. -/
def IsPrimaryField (σ : LetterRep D F) (φ : F × ℤ → M →ₗ[R] N) : Prop :=
  ∀ (a : G) (n : ℤ) (f : F) (i : ℤ) (v : M), genMode (D := D) N a n (φ (f, i) v) =
    φ (f, i) (genMode (D := D) M a n v) + Finsupp.linearCombination R (fun g => φ (g, i - n) v) (σ.act a f)

variable (N) in
/-- The operators `a₍ₙ₎ - xⁿ a` on columns `ψ_f(x) = ∑ᵢ ψ_{f,i} xⁱ` of series with coefficients in a module. In the
second term `a` acts on the index `f` by the representation `σ`. -/
def seriesMode (σ : LetterRep D F) (a : G) (n : ℤ) : Module.End R (F × ℤ → N) where
  toFun ψ y := genMode (D := D) N a n (ψ y) - Finsupp.linearCombination R (fun g => ψ (g, y.2 - n)) (σ.act a y.1)
  map_add' ψ ψ' := funext fun y => by
    simp only [Pi.add_apply, map_add, linComb_add]
    abel
  map_smul' c ψ := funext fun y => by
    simp only [Pi.smul_apply, map_smul, linComb_smul, RingHom.id_apply, smul_sub]

omit [Algebra ℚ R] in
/-- Linear combinations of differences. -/
private theorem linComb_sub {S P : Type*} [AddCommGroup P] [Module R P] (v w : S → P) (l : S →₀ R) :
    Finsupp.linearCombination R (fun c => v c - w c) l =
      Finsupp.linearCombination R v l - Finsupp.linearCombination R w l := by
  simp only [Finsupp.linearCombination_apply, smul_sub, Finsupp.sum_sub]

/-- The value of a product of two of these operators. -/
private theorem seriesMode_mul (σ : LetterRep D F) (a b : G) (m n : ℤ) (ψ : F × ℤ → N) (f : F) (i : ℤ) :
    seriesMode N σ a m (seriesMode N σ b n ψ) (f, i) =
      genMode (D := D) N a m (genMode (D := D) N b n (ψ (f, i))) -
        Finsupp.linearCombination R (fun g => genMode (D := D) N a m (ψ (g, i - n))) (σ.act b f) -
          Finsupp.linearCombination R (fun g => genMode (D := D) N b n (ψ (g, i - m))) (σ.act a f) +
            Finsupp.linearCombination R (fun g => ψ (g, i - (m + n)))
              (Finsupp.linearCombination R (σ.act b) (σ.act a f)) := by
  change genMode (D := D) N a m (genMode (D := D) N b n (ψ (f, i)) -
      Finsupp.linearCombination R (fun g => ψ (g, i - n)) (σ.act b f)) -
    Finsupp.linearCombination R (fun g => genMode (D := D) N b n (ψ (g, i - m)) -
      Finsupp.linearCombination R (fun h => ψ (h, i - m - n)) (σ.act b g)) (σ.act a f) = _
  rw [map_sub, map_linComb, linComb_sub, map_linComb (Finsupp.linearCombination R fun g => ψ (g, i - (m + n)))]
  simp only [sub_sub i m n]
  abel

/-- **The operators `a₍ₙ₎ - xⁿ a` satisfy the relations of the modes.** -/
theorem seriesMode_satisfies (σ : LetterRep D F) : ModeAlg.Satisfies D (seriesMode N σ) := fun a b m n => by
  refine LinearMap.ext fun ψ => funext fun ⟨f, i⟩ => ?_
  have e1 := map_linComb (LinearMap.proj (R := R) (φ := fun _ : F × ℤ => N) (f, i) ∘ₗ LinearMap.applyₗ (R := R) ψ)
    (fun c => seriesMode N σ c (m + n)) (D.lin a b)
  have e2 : (Finsupp.linearCombination R (fun c => seriesMode N σ c (m + n)) (D.lin a b)) ψ (f, i) =
      Finsupp.linearCombination R (fun c => genMode (D := D) N c (m + n) (ψ (f, i))) (D.lin a b) -
        Finsupp.linearCombination R (fun g => ψ (g, i - (m + n)))
          (Finsupp.linearCombination R (fun c => σ.act c f) (D.lin a b)) := by
    refine e1.trans ?_
    rw [map_linComb (Finsupp.linearCombination R fun g => ψ (g, i - (m + n))), ← linComb_sub]
    rfl
  have e3 := genMode_comm (D := D) a b m n (ψ (f, i))
  rw [σ.act_lin, sg_eq_one, one_smul, map_sub] at e2
  simp only [LinearMap.add_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.add_apply, Pi.smul_apply, e2,
    seriesMode_mul, show Parity.koszulSign R (D.par a) (D.par b) = 1 from sg_eq_one a b, one_smul, add_comm n m, e3]
  abel

namespace IsPrimaryField

variable {σ : LetterRep D F} {φ : F × ℤ → M →ₗ[R] N} (hφ : IsPrimaryField σ φ)

include hφ in
/-- **Translations.** Let `P` and `P'` be operators on the two modules with `[P, a₍ₙ₎] = -n e a₍ₙ₋₁₎`, for example `e`
times the operators `L₋₁`. If `φ` is primary, then the series `P'φ_f(x) - φ_f(x)P - e ∂φ_f(x)` are primary of the same
type. Here `φ_f(x) = x^s ∑ᵢ φ_{f,i} xⁱ`. -/
theorem translation {P : Module.End R M} {P' : Module.End R N} {e : R}
    (hP : ∀ (a : G) (n : ℤ) (v : M), P (genMode (D := D) M a n v) =
      genMode (D := D) M a n (P v) - (n * e) • genMode (D := D) M a (n - 1) v)
    (hP' : ∀ (a : G) (n : ℤ) (v : N), P' (genMode (D := D) N a n v) =
      genMode (D := D) N a n (P' v) - (n * e) • genMode (D := D) N a (n - 1) v) (s : R) :
    IsPrimaryField σ fun y => P' ∘ₗ φ y - φ y ∘ₗ P - (e * ((y.2 : R) + 1 + s)) • φ (y.1, y.2 + 1) := fun a n f i v => by
  have h1 := fun u => sub_eq_iff_eq_add.mp (hP' a n u).symm
  have h2 := fun u => sub_eq_iff_eq_add.mp (hP a n u).symm
  have e1 : ∀ (B : N →ₗ[R] N) (k : ℤ) (u : M), B (Finsupp.linearCombination R (fun g => φ (g, k) u) (σ.act a f)) =
      Finsupp.linearCombination R (fun g => B (φ (g, k) u)) (σ.act a f) := fun B k u => map_linComb B _ _
  have e3 : Finsupp.linearCombination R (fun g => (e * (((i - n : ℤ) : R) + 1 + s)) • φ (g, i - n + 1) v) (σ.act a f) =
      (e * (((i - n : ℤ) : R) + 1 + s)) • Finsupp.linearCombination R (fun g => φ (g, i - n + 1) v) (σ.act a f) :=
    linComb_smul _ _ _
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub, map_smul, linComb_sub, e3]
  rw [h1, hφ, hφ, hφ, hφ, map_add, e1, h2, map_add, map_smul, show i - (n - 1) = i - n + 1 by ring,
    show i + 1 - n = i - n + 1 by ring]
  push_cast
  module

include hφ in
/-- The difference of two primary fields of the same type is primary. -/
theorem sub {φ' : F × ℤ → M →ₗ[R] N} (hφ' : IsPrimaryField σ φ') : IsPrimaryField σ fun y => φ y - φ' y :=
  fun a n f i v => by
    simp only [LinearMap.sub_apply, map_sub, linComb_sub]
    rw [hφ a n f i v, hφ' a n f i v]
    abel

end IsPrimaryField

end Primary

/-! ### Primary fields that start from an induced module -/

section PrimaryInduced

variable [VertexModule R D.Voa N] {ρ : LetterRep D J} {σ : LetterRep D F}

attribute [local instance] weylVertexModule

/-- A primary field that starts from the induced module and vanishes on the vectors `m_j` is zero. -/
theorem IsPrimaryField.eq_zero_of_weylVec {φ : F × ℤ → weyl ρ →ₗ[R] N} (hφ : IsPrimaryField σ φ)
    (h0 : ∀ j y, φ y (weylVec ρ j) = 0) (y : F × ℤ) : φ y = 0 := by
  let S : Submodule R (weyl ρ) := ⨅ y, LinearMap.ker (φ y)
  have hS : ∀ v, v ∈ S ↔ ∀ y, φ y v = 0 := fun v => by simp only [S, Submodule.mem_iInf, LinearMap.mem_ker]
  have h1 : S = ⊤ := weyl_eq_top ρ (fun j => (hS _).mpr (h0 j)) fun a m _ v hv => (hS _).mpr fun y => by
    have h2 := hφ a m y.1 y.2 v
    rw [(hS v).mp hv, map_zero, linComb_eq_zero (fun g => (hS v).mp hv _), add_zero] at h2
    exact h2.symm
  exact LinearMap.ext fun v => (hS v).mp (h1 ▸ Submodule.mem_top) y

/-- **Uniqueness.** Two primary fields of the same type that start from the induced module are equal, if they agree on
the vectors `m_j`. -/
theorem IsPrimaryField.ext_of_weylVec {φ φ' : F × ℤ → weyl ρ →ₗ[R] N} (hφ : IsPrimaryField σ φ)
    (hφ' : IsPrimaryField σ φ') (h0 : ∀ j y, φ y (weylVec ρ j) = φ' y (weylVec ρ j)) : φ = φ' :=
  funext fun y => sub_eq_zero.mp ((hφ.sub hφ').eq_zero_of_weylVec
    (fun j y => by rw [LinearMap.sub_apply, h0, sub_self]) y)

/-- **Existence.** Let `D` satisfy the Jacobi identity. For every `j` let `u_{j,f}(x) = ∑ᵢ u_{j,f,i} xⁱ`, `f ∈ F`, be
series with coefficients in a module `N`, such that for all generators `a` and all `n ≥ 0`

`a₍ₙ₎u_{j,f}(x) = xⁿ u_{j,a·f}(x) + δ_{n,0} u_{a·j,f}(x)`.

Then there is a primary field `φ_f(x)` of the type `σ` from the induced module of `ρ` to `N` with
`φ_f(x)m_j = u_{j,f}(x)`. -/
theorem exists_isPrimaryField (h : IsLie D) {u : J → F × ℤ → N} (hu : ∀ (a : G) (n : ℤ), 0 ≤ n → ∀ j f i,
      genMode (D := D) N a n (u j (f, i)) = Finsupp.linearCombination R (fun g => u j (g, i - n)) (σ.act a f) +
        if n = 0 then Finsupp.linearCombination R (fun k => u k (f, i)) (ρ.act a j) else 0) :
    ∃ φ : F × ℤ → weyl ρ →ₗ[R] N, IsPrimaryField σ φ ∧ ∀ j y, φ y (weylVec ρ j) = u j y := by
  have hu0 : ∀ a j, seriesMode N σ a 0 (u j) = Finsupp.linearCombination R u (ρ.act a j) := fun a j =>
    funext fun y => by
      refine Eq.trans ?_ (map_linComb (LinearMap.proj (R := R) (φ := fun _ : F × ℤ => N) y) u (ρ.act a j)).symm
      change genMode (D := D) N a 0 (u j y) - _ = _
      rw [hu a 0 le_rfl, ite_eq_left rfl, add_sub_cancel_left]
      rfl
  have hu1 : ∀ a j (m : ℤ), 0 < m → seriesMode N σ a m (u j) = 0 := fun a j m hm => funext fun y => by
    change genMode (D := D) N a m (u j y) - _ = (0 : N)
    rw [hu a m hm.le, ite_eq_right hm.ne', add_zero, sub_self]
  obtain ⟨L, h1, h2⟩ := exists_weylMap ρ h (seriesMode_satisfies (N := N) σ) hu0 hu1
  refine ⟨fun y => LinearMap.proj y ∘ₗ L, fun a n f i v => ?_, fun j y => congrFun (h1 j) y⟩
  have h3 : L (genMode (D := D) (weyl ρ) a n v) (f, i) = genMode (D := D) N a n (L v (f, i)) -
      Finsupp.linearCombination R (fun g => L v (g, i - n)) (σ.act a f) := congrFun (h2 a n v) (f, i)
  exact (eq_sub_iff_add_eq.mp h3).symm

end PrimaryInduced

/-! ### Primary fields that start from the vacuum module -/

section PrimaryVacuum

variable [VertexModule R D.Voa N]

attribute [local instance] VertexModule.adjoint

/-- **Fields that start from the vacuum module.** Let `E` be an operator on a module `N` with `[E, a₍ₙ₎] = -n a₍ₙ₋₁₎`
for all `a ∈ Voa D`, and let `w_f` be vectors with `a₍ₙ₎w_f = 0` for `n > 0` and `a₍₀₎w_f = w_{a·f}` for all generators
`a`. Then the fields `φ_f(x)b = e^{xE} Y(b, -x)w_f` are primary of the type `σ`. -/
theorem isPrimaryField_fieldOfVector {σ : LetterRep D F} {w : F → N} {E : Module.End R N}
    (hE : ∀ (a : D.Voa) (n : ℤ) (x : N), E (VertexModule.act (R := R) n a x) =
      VertexModule.act (R := R) n a (E x) - (n : R) • VertexModule.act (R := R) (n - 1) a x)
    (hpos : ∀ (a : G) (n : ℤ), 0 < n → ∀ f, genMode (D := D) N a n (w f) = 0)
    (hzero : ∀ a f, genMode (D := D) N a 0 (w f) = Finsupp.linearCombination R w (σ.act a f)) :
    IsPrimaryField σ fun y => fieldOfVector (V := D.Voa) E y.2 (w y.1) := fun a n f i v => by
  refine (act_fieldOfVector_of_pos hE (fun j hj => hpos a j (by exact_mod_cast hj) f) n i v).trans ?_
  have h1 := hzero a f
  rw [genMode] at h1
  rw [h1]
  refine congrArg₂ (· + ·) rfl ?_
  exact map_linComb ((fieldOfVector (V := D.Voa) E (i - n)).flip v) w (σ.act a f)

end PrimaryVacuum

/-! ### Products of two primary fields -/

section Products

variable {F' : Type*}

omit [IsEven D] in
/-- Linear combinations of arrays with regular parts. -/
private theorem regular_linComb {S : Type*} {μ : R} {Ψ : S → ℤ → ℤ → N} (h : ∀ s, ∃ K, HasRegularPart μ K (Ψ s))
    (l : S →₀ R) : (∃ K, HasRegularPart μ K fun i j => Finsupp.linearCombination R (fun s => Ψ s i j) l) ∧
      ∀ (κ : R) (d : ℕ) (i : ℤ), taylorCoeff κ (mulPower μ fun i j => Finsupp.linearCombination R (fun s => Ψ s i j) l)
        d i = Finsupp.linearCombination R (fun s => taylorCoeff κ (mulPower μ (Ψ s)) d i) l := by
  induction l using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    exact ⟨⟨0, HasRegularPart.zero⟩, fun κ d i => by simp [taylorCoeff, antiSum, mulPower]⟩
  | add l l' h1 h2 =>
    obtain ⟨⟨K, hK⟩, h1⟩ := h1
    obtain ⟨⟨K', hK'⟩, h2⟩ := h2
    have hK := hK.mono (Nat.le_add_right K K')
    have hK' := hK'.mono (Nat.le_add_left K' K)
    have e := hK.add_smul hK' 1
    simp only [one_smul, ← map_add] at e
    refine ⟨⟨_, e⟩, fun κ d i => ?_⟩
    have e2 := hK.taylorCoeff_add_smul hK' 1 κ d i
    simp only [one_smul, ← map_add] at e2
    rw [e2, h1, h2, ← map_add]
  | single s r =>
    obtain ⟨K, hK⟩ := h s
    simp only [Finsupp.linearCombination_single]
    exact ⟨⟨K, hK.map (LinearMap.lsmul R N r)⟩, fun κ d i => hK.taylorCoeff_map (LinearMap.lsmul R N r) κ d i⟩

omit [Algebra ℚ R] in
/-- Linear combinations of multiples of one vector. -/
private theorem linComb_ite {S : Type*} (r : S → R) (l : S →₀ R) (p : Prop) [Decidable p] (v : N) :
    Finsupp.linearCombination R (fun s => if p then r s • v else 0) l =
      if p then Finsupp.linearCombination R r l • v else 0 := by
  split_ifs
  · exact (map_linComb (LinearMap.toSpanSingleton R N v) r l).symm
  · exact linComb_eq_zero (fun _ => rfl) l

variable [VertexModule R D.Voa M] [VertexModule R D.Voa N] {σ : LetterRep D F} {σ' : LetterRep D F'}
  {φ : F × ℤ → M →ₗ[R] N} {χ : F' × ℤ → N →ₗ[R] M}

/-- The property of a vector `v` that the products `φ_f(x)χ_g(x')v` begin with `t_{fg} (x - x')^{-μ} v`. -/
private def BeginsWith (φ : F × ℤ → M →ₗ[R] N) (χ : F' × ℤ → N →ₗ[R] M) (μ κ : R) (t : F → F' → R) (v : N) : Prop :=
  ∀ f g, (∃ K, HasRegularPart μ K fun i j => φ (f, i) (χ (g, j) v)) ∧
    ∀ i, taylorCoeff κ (mulPower μ fun i j => φ (f, i) (χ (g, j) v)) 0 i = if i = 0 then t f g • v else 0

/-- This property is preserved by the modes of the generators. -/
private theorem BeginsWith.genMode (hφ : IsPrimaryField σ φ) (hχ : IsPrimaryField σ' χ) {μ κ : R} {t : F → F' → R}
    (ht : ∀ a f g, Finsupp.linearCombination R (fun f' => t f' g) (σ.act a f) +
      Finsupp.linearCombination R (t f) (σ'.act a g) = 0) {v : N} (hv : BeginsWith φ χ μ κ t v) (a : G) (n : ℤ) :
    BeginsWith φ χ μ κ t (genMode (D := D) N a n v) := fun f g => by
  have e1 : ∀ i j, φ (f, i) (χ (g, j) (VertexAlgebraTools.genMode (D := D) N a n v)) =
      VertexAlgebraTools.genMode (D := D) N a n (φ (f, i) (χ (g, j) v)) -
        Finsupp.linearCombination R (fun f' => φ (f', i - n) (χ (g, j) v)) (σ.act a f) -
          Finsupp.linearCombination R (fun g' => φ (f, i) (χ (g', j - n) v)) (σ'.act a g) := fun i j => by
    have h1 := hχ a n g j v
    have h2 := congrArg (φ (f, i)) h1
    rw [map_add, map_linComb] at h2
    rw [hφ a n f i (χ (g, j) v), h2]
    abel
  -- the three terms have regular parts
  obtain ⟨K, hK⟩ := (hv f g).1
  have hB := regular_linComb (μ := μ) (Ψ := fun f' i j => φ (f', i - n) (χ (g, j) v)) (fun f' => by
    obtain ⟨L, hL⟩ := (hv f' g).1
    exact ⟨L + n.natAbs, hL.moveLeft (n := n) (by omega) (by omega)⟩) (σ.act a f)
  have hC := regular_linComb (μ := μ) (Ψ := fun g' i j => φ (f, i) (χ (g', j - n) v)) (fun g' => by
    obtain ⟨L, hL⟩ := (hv f g').1
    exact ⟨L + n.natAbs, hL.moveRight (n := n) (by omega) (by omega)⟩) (σ'.act a g)
  obtain ⟨⟨K₁, hB₁⟩, hB₂⟩ := hB
  obtain ⟨⟨K₂, hC₁⟩, hC₂⟩ := hC
  have hA := (hK.map (VertexAlgebraTools.genMode (D := D) N a n)).mono (show K ≤ K + K₁ + K₂ by omega)
  have hB₁ := hB₁.mono (show K₁ ≤ K + K₁ + K₂ by omega)
  have hC₁ := hC₁.mono (show K₂ ≤ K + K₁ + K₂ by omega)
  have hAB := hA.add_smul hB₁ (-1)
  have hABC := hAB.add_smul hC₁ (-1)
  simp only [neg_smul, one_smul, ← sub_eq_add_neg, ← e1] at hABC
  refine ⟨⟨_, hABC⟩, fun i => ?_⟩
  have h1 := hAB.taylorCoeff_add_smul hC₁ (-1) κ 0 i
  rw [hA.taylorCoeff_add_smul hB₁, hK.taylorCoeff_map, hB₂, hC₂] at h1
  simp only [neg_smul, one_smul, ← sub_eq_add_neg, ← e1] at h1
  rw [h1, (hv f g).2]
  have h2 : ∀ f', taylorCoeff κ (mulPower μ fun i j => φ (f', i - n) (χ (g, j) v)) 0 i =
      if i = n then t f' g • v else 0 := fun f' => by
    rw [HasRegularPart.taylorCoeff_moveLeft μ (fun i j => φ (f', i) (χ (g, j) v)), (hv f' g).2]
    simp only [sub_eq_zero]
  have h3 : ∀ g', taylorCoeff κ (mulPower μ fun i j => φ (f, i) (χ (g', j - n) v)) 0 i =
      if i = n then t f g' • v else 0 := fun g' => by
    obtain ⟨L, hL⟩ := (hv f g').1
    rw [hL.taylorCoeff_moveRight κ 0 i n, Finset.sum_range_one, genChoose_zero_right, one_smul, Nat.cast_zero, add_zero,
      Nat.sub_zero, (hv f g').2]
    simp only [sub_eq_zero]
  have h5 := ht a f g
  simp only [h2, h3]
  rw [linComb_ite (fun f' => t f' g), linComb_ite (t f), sub_sub]
  by_cases hi : i = n
  · rw [ite_eq_left hi, ite_eq_left hi, ← add_smul, h5, zero_smul, sub_zero,
      apply_ite (VertexAlgebraTools.genMode N a n), map_smul, map_zero]
  · rw [ite_eq_right hi, ite_eq_right hi, add_zero, sub_zero, apply_ite (VertexAlgebraTools.genMode N a n), map_smul,
      map_zero]

end Products

section Channel

variable {F' : Type*} [VertexModule R D.Voa M] {σ : LetterRep D F} {σ' : LetterRep D F'}

attribute [local instance] VertexModule.adjoint

/-- **Products of two primary fields in the channel of the vacuum.** Let `φ_f(x) = x^s ∑ᵢ φ_{f,i} xⁱ` be a primary field
of the type `σ` from a module `M` to the vacuum module `Voa D`, and let `χ_g(x) = ∑ⱼ χ_{g,j} xʲ` be a primary field of
the type `σ'` from `Voa D` to `M`, whose powers of `x` are bounded below on every vector. Suppose that

* translations act by derivatives, `[P, φ] = ∂φ` and `[P, χ] = ∂χ`, where `P` stands for the translation operator of
  `Voa D` and for an operator on `M`;
* on the vacuum, `χ_g(x)|0⟩ = w_g + O(x)`, and `φ_f(x)w_g = x^s (t_{fg}|0⟩ + O(x))`, with an invariant matrix of numbers
  `t_{fg}`, that is `t_{a·f,g} + t_{f,a·g} = 0`.

Then `φ_f(x) χ_g(x') = (x - x')^s (t_{fg} + O(x - x'))` on `Voa D`. -/
theorem IsPrimaryField.exists_isVacuumChannel {φ : F × ℤ → M →ₗ[R] D.Voa} {χ : F' × ℤ → D.Voa →ₗ[R] M}
    (hφ : IsPrimaryField σ φ) (hχ : IsPrimaryField σ' χ) (hb : ∀ g v, ∃ K : ℕ, ∀ j : ℤ, j < -K → χ (g, j) v = 0)
    {P : Module.End R M} {s μ : R}
    (hP : ∀ f i v, T (𝕜 := R) (φ (f, i) v) = φ (f, i) (P v) + ((i : R) + 1 + s) • φ (f, i + 1) v)
    (hP' : ∀ g j v, P (χ (g, j) v) = χ (g, j) (T (𝕜 := R) v) + ((j : R) + 1) • χ (g, j + 1) v) {t : F → F' → R}
    (ht : ∀ a f g, Finsupp.linearCombination R (fun f' => t f' g) (σ.act a f) +
      Finsupp.linearCombination R (t f) (σ'.act a g) = 0)
    (h0 : ∀ g j, j < 0 → χ (g, j) (vac (𝕜 := R)) = 0) (h1 : ∀ f g i, i < 0 → φ (f, i) (χ (g, 0) (vac (𝕜 := R))) = 0)
    (h2 : ∀ f g, φ (f, 0) (χ (g, 0) (vac (𝕜 := R))) = t f g • vac (𝕜 := R)) (hs : s + μ = 0) (f : F) (g : F') :
    ∃ h : IsVacuumChannel (fun i => φ (f, i)) (fun j => χ (g, j)) μ,
      ∀ i, fusion h 0 (i, 0) = if i = 0 then t f g • LinearMap.id else 0 := by
  -- the statement on the vacuum
  have hvac : BeginsWith φ χ μ 0 t (vac (𝕜 := R)) := fun f g => by
    have e1 : ∀ i j : ℤ, T (𝕜 := R) (φ (f, i) (χ (g, j) (vac (𝕜 := R)))) =
        ((i : R) + 1 + s) • φ (f, i + 1) (χ (g, j) (vac (𝕜 := R))) +
          ((j : R) + 1) • φ (f, i) (χ (g, j + 1) (vac (𝕜 := R))) := fun i j => by
      rw [hP, hP', T_vac, map_zero, zero_add, map_smul, add_comm]
    have e2 : ∀ i j : ℤ, j < 0 → φ (f, i) (χ (g, j) (vac (𝕜 := R))) = 0 := fun i j hj => by rw [h0 g j hj, map_zero]
    refine ⟨⟨0, hasRegularPart_of_translation hs e1 e2 (h1 f g)⟩, fun i => ?_⟩
    rw [taylorCoeff_of_translation hs e1 e2 (h1 f g) (by rw [h2, map_smul, T_vac, smul_zero]), h2]
  -- the vectors with this property are preserved by the modes
  let S : Submodule R D.Voa :=
    { carrier := {v | BeginsWith φ χ μ 0 t v}
      add_mem' := fun {v w} hv hw f g => by
        obtain ⟨⟨K, hK⟩, h3⟩ := hv f g
        obtain ⟨⟨L, hL⟩, h4⟩ := hw f g
        have hK := hK.mono (Nat.le_add_right K L)
        have hL := hL.mono (Nat.le_add_left L K)
        have e1 := hK.add_smul hL 1
        have e2 := fun i => hK.taylorCoeff_add_smul hL 1 0 0 i
        simp only [one_smul, ← map_add] at e1 e2
        refine ⟨⟨_, e1⟩, fun i => ?_⟩
        rw [e2, h3, h4]
        split_ifs
        · rw [smul_add]
        · rw [add_zero]
      zero_mem' := fun f g => by
        simp only [map_zero, smul_zero, ite_self]
        exact ⟨⟨0, HasRegularPart.zero⟩, fun i => by simp [taylorCoeff, antiSum, mulPower]⟩
      smul_mem' := fun c v hv f g => by
        obtain ⟨⟨K, hK⟩, h3⟩ := hv f g
        have e1 := hK.map (LinearMap.lsmul R D.Voa c)
        have e2 := fun i => hK.taylorCoeff_map (LinearMap.lsmul R D.Voa c) 0 0 i
        simp only [LinearMap.lsmul_apply, ← map_smul] at e1 e2
        refine ⟨⟨K, e1⟩, fun i => ?_⟩
        rw [e2, h3, smul_ite, smul_zero, smul_comm] }
  have hS : S = ⊤ := Voa.eq_top_of_mem D hvac fun a n v hv => by
    have h3 := BeginsWith.genMode hφ hχ ht hv a n
    rwa [genMode, VertexModule.adjoint_act, Voa.prod_gen] at h3
  have hall : ∀ v, BeginsWith φ χ μ 0 t v := fun v => (hS ▸ Submodule.mem_top : v ∈ S)
  refine ⟨⟨hb g, fun v => ?_⟩, fun i => LinearMap.ext fun v => ?_⟩
  · obtain ⟨⟨K, hK⟩, -⟩ := hall v f g
    exact ⟨K, hK.left⟩
  · rw [fusion_apply, (hall v f g).2]
    split_ifs <;> rfl

end Channel

end VertexAlgebraTools
