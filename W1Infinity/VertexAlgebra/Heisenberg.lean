module

public import W1Infinity.VertexAlgebra.Current
public import W1Infinity.VertexAlgebra.Graph
public import W1Infinity.VertexAlgebra.Commutant
public import W1Infinity.VertexAlgebra.BosonScaling
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Heisenberg algebra and its universal property

* `bosonHomEquiv` identifies maps out of any finite number of free bosons with families of
  currents having the specified double poles and regular mixed products. The level can be zero.
* `heisenbergHom`: a current `a` of level `κ` in a vertex algebra `V` defines a homomorphism from one
  free boson of level `κ` to `V` with `j ↦ a`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The basis of words in free bosons -/

section Basis

variable {L : ℕ} {κ : R}

/-- Creation words in free bosons are monomials. -/
theorem modeWord_boson_val (l : List (Fin L × ℕ)) :
    (modeWord R (fun i : Fin L => MultiHeisenbergVOA.J (κ := κ) i) l).val =
      (l.map fun p => (MvPolynomial.X p : MvPolynomial (Fin L × ℕ) R)).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [modeWord_cons, MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_neg_val, ih,
      List.map_cons, List.prod_cons]

/-- A list of the letters of a monomial, with multiplicity. -/
def letterList (m : (Fin L × ℕ) →₀ ℕ) : List (Fin L × ℕ) := (Finsupp.toMultiset m).toList

omit [Algebra ℚ R] in
theorem prod_letterList (m : (Fin L × ℕ) →₀ ℕ) :
    ((letterList m).map fun p => (MvPolynomial.X p : MvPolynomial (Fin L × ℕ) R)).prod =
      MvPolynomial.monomial m 1 := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, letterList, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index
      (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), MvPolynomial.monomial_eq, map_one, one_mul]

theorem exists_perm_letterList (l : List (Fin L × ℕ)) : ∃ m, (letterList m).Perm l := by
  classical
  refine ⟨Multiset.toFinsupp (l : Multiset (Fin L × ℕ)), ?_⟩
  rw [← Multiset.coe_eq_coe, letterList, Multiset.coe_toList, Multiset.toFinsupp_toMultiset]

theorem isUnit_wordFactorial {ι : Type*} (l : List (ι × ℕ)) : IsUnit (wordFactorial l : R) := by
  have h : (wordFactorial l : ℚ) ≠ 0 := by
    have : wordFactorial l ≠ 0 := by
      refine List.prod_ne_zero fun h => ?_
      obtain ⟨p, _, hp⟩ := List.mem_map.mp h
      exact Nat.factorial_ne_zero _ hp
    exact_mod_cast this
  have h1 := (IsUnit.mk0 _ h).map (algebraMap ℚ R)
  rwa [map_natCast] at h1

/-- The basis of ordered words `derivWord` in free bosons. -/
def bosonBasis (L : ℕ) (κ : R) :
    Module.Basis ((Fin L × ℕ) →₀ ℕ) R (MultiHeisenbergVOA R L κ) :=
  ((MvPolynomial.basisMonomials (Fin L × ℕ) R).map
    (MultiHeisenbergVOA.toPolyEquiv (𝕜 := R) (L := L) (κ := κ)).symm).isUnitSMul
      fun m => isUnit_wordFactorial (R := R) (letterList m)

theorem bosonBasis_apply (m : (Fin L × ℕ) →₀ ℕ) : bosonBasis L κ m =
    derivWord R (fun i : Fin L => MultiHeisenbergVOA.J (κ := κ) i) (letterList m) := by
  rw [derivWord_eq, bosonBasis, Module.Basis.isUnitSMul_apply, Module.Basis.map_apply]
  congr 1
  apply MultiHeisenbergVOA.ext
  rw [modeWord_boson_val, prod_letterList, MvPolynomial.coe_basisMonomials]
  rfl

end Basis

/-! ### The universal property of the Heisenberg algebra -/

section Universal

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {a : V} {κ : R}

theorem boson_current {L : ℕ} (κ : R) (i : Fin L) :
    IsCurrent (R := R) (MultiHeisenbergVOA.J (κ := κ) i) κ where
  zero := MultiHeisenbergVOA.J_prod_zero i i
  one := by
    have h := MultiHeisenbergVOA.J_prod_one (𝕜 := R) (κ := κ) i i
    rw [ite_eq_left rfl] at h
    exact h
  ge_two k hk := MultiHeisenbergVOA.J_prod_ge_two i i (by exact_mod_cast hk)

/-- A family of currents of the same level whose distinct members have regular products. -/
structure IsBosonFamily {ι : Type*} (a : ι → V) (κ : R) : Prop where
  current : ∀ i, IsCurrent (R := R) (a i) κ
  regular : ∀ i j, i ≠ j → ∀ n : ℕ, prod (𝕜 := R) n (a i) (a j) = 0

variable {L : ℕ} {b : Fin L → V}

/-- The coordinate fields of the polynomial model satisfy the current relations. -/
theorem bosonFamily (L : ℕ) (κ : R) :
    IsBosonFamily (fun i : Fin L => MultiHeisenbergVOA.J (κ := κ) i) κ where
  current := boson_current κ
  regular i j hij n := by
    rcases n with _ | _ | n
    · exact MultiHeisenbergVOA.J_prod_zero i j
    · have he := MultiHeisenbergVOA.J_prod_one (κ := κ) i j
      rw [ite_eq_right hij, zero_smul] at he
      exact he
    · exact MultiHeisenbergVOA.J_prod_ge_two i j (by omega)

/-- If a family satisfies the current relations, so does its image under a vertex algebra homomorphism. -/
theorem IsBosonFamily.map {ι W : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W]
    {c : ι → V} (h : IsBosonFamily c κ) (φ : VertexAlgHom R V W) :
    IsBosonFamily (fun i => φ (c i)) κ where
  current i := {
    zero := by rw [← VertexAlgHom.map_prod, (h.current i).zero, map_zero]
    one := by rw [← VertexAlgHom.map_prod, (h.current i).one, map_smul, VertexAlgHom.map_vac]
    ge_two := fun n hn => by rw [← VertexAlgHom.map_prod, (h.current i).ge_two n hn, map_zero] }
  regular i j hij n := by rw [← VertexAlgHom.map_prod, h.regular i j hij n, map_zero]

/-- The graph of a family of currents has only scalar double poles. -/
theorem IsBosonFamily.poleBound (h : IsBosonFamily b κ) :
    PoleBound R (fun i => (MultiHeisenbergVOA.J (κ := κ) i, b i)) fun _ => 1 := by
  refine ⟨fun _ => Nat.one_pos, fun i j n => ?_⟩
  have H := bosonFamily L κ
  by_cases e : i = j
  · subst j
    rcases n with _ | _ | n
    · exact (Prod.ext (H.current i).zero (h.current i).zero :
        prod (𝕜 := R) 0 (MultiHeisenbergVOA.J i, b i) (MultiHeisenbergVOA.J (κ := κ) i, b i) = 0) ▸
        zero_mem _
    · have e : prod (𝕜 := R) ((0 + 1 : ℕ) : ℤ) (MultiHeisenbergVOA.J (κ := κ) i, b i)
          (MultiHeisenbergVOA.J i, b i) = κ • vac (𝕜 := R) :=
        Prod.ext (H.current i).one (h.current i).one
      rw [e]
      exact Submodule.smul_mem _ _ vac_mem_wordSpan
    · have e : prod (𝕜 := R) ((n + 1 + 1 : ℕ) : ℤ) (MultiHeisenbergVOA.J (κ := κ) i, b i)
          (MultiHeisenbergVOA.J i, b i) = 0 :=
        Prod.ext ((H.current i).ge_two _ (by omega)) ((h.current i).ge_two _ (by omega))
      rw [e]
      exact zero_mem _
  · have hz : prod (𝕜 := R) n (MultiHeisenbergVOA.J (κ := κ) i, b i)
        (MultiHeisenbergVOA.J j, b j) = 0 := Prod.ext (H.regular i j e n) (h.regular i j e n)
    rw [hz]
    exact zero_mem _

/-- Send the free bosons to a family of currents, including at a noninvertible level. -/
def bosonHom (h : IsBosonFamily b κ) : VertexAlgHom R (MultiHeisenbergVOA R L κ) V :=
  homOfPoles (g := fun i => MultiHeisenbergVOA.J (κ := κ) i) (g' := b)
    (bosonBasis L κ) letterList bosonBasis_apply exists_perm_letterList h.poleBound

/-- The induced homomorphism has the prescribed values on the currents. -/
@[simp] theorem bosonHom_J (h : IsBosonFamily b κ) (i : Fin L) :
    bosonHom h (MultiHeisenbergVOA.J i) = b i :=
  homOfPoles_gen (g := fun i => MultiHeisenbergVOA.J (κ := κ) i) (g' := b)
    (bosonBasis L κ) letterList bosonBasis_apply exists_perm_letterList h.poleBound i

/-- Two maps out of a free boson algebra agree if they agree on its currents. -/
theorem bosonHom_ext {φ ψ : VertexAlgHom R (MultiHeisenbergVOA R L κ) V}
    (h : ∀ i : Fin L, φ (MultiHeisenbergVOA.J i) = ψ (MultiHeisenbergVOA.J i)) : φ = ψ := by
  have e := (isVertexHom_of_hom φ).ext_of_words (isVertexHom_of_hom ψ) (allWords_J κ) h
  exact VertexAlgHom.ext fun v => DFunLike.congr_fun e v

variable (R V) in
/-- Maps from `L` free bosons correspond to `L` currents of level `κ` with regular mixed products. -/
def bosonHomEquiv (L : ℕ) (κ : R) : VertexAlgHom R (MultiHeisenbergVOA R L κ) V ≃
    {c : Fin L → V // IsBosonFamily c κ} where
  toFun φ := ⟨_, (bosonFamily L κ).map φ⟩
  invFun c := bosonHom c.property
  left_inv _ := bosonHom_ext (bosonHom_J _)
  right_inv _ := Subtype.ext (funext (bosonHom_J _))

/-- A single current is a family of size one. -/
theorem IsCurrent.singleton (h : IsCurrent a κ) : IsBosonFamily (fun _ : Fin 1 => a) κ :=
  ⟨fun _ => h, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

/-- The pole bound for one current. -/
theorem heisenberg_poleBound (h : IsCurrent (R := R) a κ) :
    PoleBound R (fun i : Fin 1 => (MultiHeisenbergVOA.J (κ := κ) i, a)) fun _ => 1 :=
  h.singleton.poleBound

/-- The homomorphism from one free boson defined by a current. -/
def heisenbergHom (h : IsCurrent (R := R) a κ) : VertexAlgHom R (MultiHeisenbergVOA R 1 κ) V :=
  bosonHom h.singleton

/-- The single free generator maps to the given current. -/
@[simp] theorem heisenbergHom_J (h : IsCurrent (R := R) a κ) (i : Fin 1) :
    heisenbergHom h (MultiHeisenbergVOA.J i) = a :=
  bosonHom_J h.singleton i


end Universal

end W1Infinity
