module

public import VertexAlgebraTools.Basic.Fields
public import VertexAlgebraTools.Basic.Locality
public import VertexAlgebraTools.Basic.Homomorphisms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reconstruction from strong generators

The reconstruction theorem says that mutually local fields which create a space from the vacuum define a vertex
superalgebra on this space. It is a version of Proposition 3.1 of Frenkel, Kac, Radul and Wang, arXiv:hep-th/9405121,
for a module `V` with a parity over a commutative `ℚ`-algebra `𝕜`, without the grading that is assumed there. Versions
without a grading are in Theorem 5.4.1 of A. Matsuo and K. Nagatomo, arXiv:hep-th/9706118, for superalgebras see
section 5.2.1 of M. Rosellen, arXiv:math/0607270. The criterion for homomorphisms is Proposition 5.7.9 of J. Lepowsky
and H. Li, *Introduction to Vertex Operator Algebras and Their Representations* (2004).

* `StrongGeneratorsData 𝕜 V I`: the data. On `V` there are a parity, an even vacuum `|0⟩`, an operator `T` that
  preserves the parity, with `T|0⟩ = 0`, and a family of fields `Gᵢ` (`gen i`), `i ∈ I`, that are even or odd. Any two
  of these fields are local, and each of them is local to itself. They satisfy `Gᵢ₍ₙ₎|0⟩ = 0` for `n ≥ 0` and
  `[T, Gᵢ₍ₙ₎] = -n Gᵢ₍ₙ₋₁₎`. The words in their modes with `n < 0`, applied to the vacuum, span `V`.
* `StrongGeneratorsData.reconstruct`: with such data `V` is a vertex superalgebra with the given parity, vacuum and `T`.
  The field of the vector `Gᵢ₍₋₁₎|0⟩` is `Gᵢ` (`StrongGeneratorsData.reconstruct_prod_gen`). If `V` has no odd part, it
  is a vertex algebra (`StrongGeneratorsData.reconstructEven`).
* `vertexAlgHom_of_generators`: a criterion for homomorphisms. Let `f : V → W` be a linear map between two vertex
  superalgebras that preserves the parity and the vacuum and commutes with `T`. Let `gᵢ` be vectors of `V` that are even
  or odd, and let the words in all their modes, applied to the vacuum, span `V`. If `f(gᵢ₍ₙ₎v) = f(gᵢ)₍ₙ₎f(v)` for all
  `i`, `n` and `v`, then `f` is a homomorphism.

*Proof of the theorem.* Consider all fields that arise from the identity and the `Gᵢ` by sums, multiples, derivatives
and normally ordered products (`StrongGeneratorsData.InClosure`). They are pairwise local by Dong's lemma. The map
`A ↦ A₍₋₁₎|0⟩` from the even fields of this kind to the even vectors is injective by Goddard's uniqueness theorem, and
surjective because the words span `V`; the same holds for the odd ones. Both theorems on fields are in
`VertexAlgebraTools.Basic.Fields`. The inverse maps give the state-field correspondence (`StrongGeneratorsData.field`),
and the Borcherds identity follows from locality (`VertexAlgebraTools.Basic.Locality`).

The words need not be linearly independent. The uniqueness of the structure is not stated here.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace VertexAlgebraTools

section Reconstruction

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

open VField

/-- The data `SuperSpaceData` on a module `V` without odd part, for a vacuum `|0⟩` and an operator `T` with `T|0⟩ = 0`:
the projection to the even part is the identity, and the projection to the odd part is zero. -/
def SuperSpaceData.even (vac : V) (T : V →ₗ[𝕜] V) (T_vac : T vac = 0) : SuperSpaceData 𝕜 V where
  proj p := match p with | Parity.even => LinearMap.id | Parity.odd => 0
  proj_add v := by simp
  proj_comp p q v := by cases p <;> cases q <;> simp
  vac := vac
  proj_vac := rfl
  T := T
  proj_T p v := by cases p <;> simp
  T_vac := T_vac

omit [Algebra ℚ 𝕜] in
theorem SuperSpaceData.proj_odd_vac (S : SuperSpaceData 𝕜 V) : S.proj Parity.odd S.vac = 0 := by
  have h := S.proj_comp Parity.odd Parity.even S.vac
  rw [S.proj_vac] at h
  simpa using h

omit [Algebra ℚ 𝕜] in
theorem SuperSpaceData.proj_self (S : SuperSpaceData 𝕜 V) (p : Parity) (v : V) :
    S.proj p (S.proj p v) = S.proj p v := by
  simpa using S.proj_comp p p v

omit [Algebra ℚ 𝕜] in
theorem SuperSpaceData.proj_ne (S : SuperSpaceData 𝕜 V) {p q : Parity} (h : p ≠ q) (v : V) :
    S.proj p (S.proj q v) = 0 := by
  rw [S.proj_comp, ite_eq_right h]

omit [Algebra ℚ 𝕜] in
theorem SuperSpaceData.proj_eq_zero_of_homog (S : SuperSpaceData 𝕜 V) {p q : Parity} {v : V}
    (h : p ≠ q) (hv : S.proj q v = v) : S.proj p v = 0 := by
  rw [← hv, S.proj_ne h]

/-- The data of the reconstruction theorem, a version of Proposition 3.1 of Frenkel, Kac, Radul and Wang,
arXiv:hep-th/9405121, for a module `V` over a commutative `ℚ`-algebra `𝕜`. They consist of

* a parity, an even vacuum `|0⟩` and an operator `T` on `V` (`space`);
* a family of fields `Gᵢ` (`gen i`) that are even or odd: the operators `Gᵢ₍ₙ₎` add the parity `pG i` to the parity
  of a vector. Any two of the fields are local, and each of them is local to itself. They satisfy `Gᵢ₍ₙ₎|0⟩ = 0` for
  `n ≥ 0` and `[T, Gᵢ₍ₙ₎] = -n Gᵢ₍ₙ₋₁₎` for all integers `n`.

The words in the modes `Gᵢ₍ₙ₎` with `n < 0`, applied to the vacuum, span `V`. -/
structure StrongGeneratorsData (𝕜 : Type*) (V : Type*) (I : Type*)
    [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] where
  space : SuperSpaceData 𝕜 V
  pG : I → Parity
  gen : I → VField 𝕜 V
  gen_homog : ∀ (i : I) (n : ℤ) (q : Parity) (v : V),
    space.proj (pG i + q) ((gen i).mode n (space.proj q v)) = (gen i).mode n (space.proj q v)
  gen_vac_nonneg : ∀ (i : I) (n : ℤ), 0 ≤ n → (gen i).mode n space.vac = 0
  gen_T : ∀ (i : I) (n : ℤ) (v : V),
    space.T ((gen i).mode n v) - (gen i).mode n (space.T v) = -(n : 𝕜) • (gen i).mode (n - 1) v
  gen_local : ∀ (i j : I), MutuallyLocal (pG i) (pG j) (gen i) (gen j)
  gen_span : Submodule.span 𝕜 { v : V | ∃ (l : List (I × ℤ)),
    (∀ p ∈ l, p.2 < 0) ∧ v = l.foldr (fun im w => (gen im.1).mode im.2 w) space.vac } = ⊤

namespace StrongGeneratorsData

variable {I : Type*}

/-- The fields that arise from the identity field and the fields `gen i` by sums of fields of the same parity,
multiples, derivatives and normally ordered products. The proposition `G.InClosure p A` says that `A` is a field of
this kind with the parity `p`. The field zero has both parities. -/
inductive InClosure (G : StrongGeneratorsData 𝕜 V I) : Parity → VField 𝕜 V → Prop
  | id : InClosure G Parity.even idField
  | zero (p : Parity) : InClosure G p 0
  | gen (i : I) : InClosure G (G.pG i) (G.gen i)
  | add {p : Parity} {A B : VField 𝕜 V} : InClosure G p A → InClosure G p B → InClosure G p (A + B)
  | smul {p : Parity} (c : 𝕜) {A : VField 𝕜 V} : InClosure G p A → InClosure G p (c • A)
  | deriv {p : Parity} {A : VField 𝕜 V} : InClosure G p A → InClosure G p (derivField A)
  | normalOrder {p q : Parity} {A B : VField 𝕜 V} :
      InClosure G p A → InClosure G q B → InClosure G (p + q) (normalOrderField p q A B)

theorem InClosure.sub {G : StrongGeneratorsData 𝕜 V I} {p : Parity} {A B : VField 𝕜 V}
    (hA : G.InClosure p A) (hB : G.InClosure p B) : G.InClosure p (A - B) := by
  have heq : A - B = A + (-1 : 𝕜) • B := by
    ext n v; simp [sub_eq_add_neg]
  rw [heq]
  exact InClosure.add hA (InClosure.smul (-1 : 𝕜) hB)

theorem InClosure.iter_deriv {G : StrongGeneratorsData 𝕜 V I} {p : Parity} {A : VField 𝕜 V} (r : ℕ)
    (hA : G.InClosure p A) : G.InClosure p ((derivField^[r]) A) := by
  induction r with
  | zero => exact hA
  | succ r ih => rw [Function.iterate_succ_apply']; exact InClosure.deriv ih

variable (G : StrongGeneratorsData 𝕜 V I)

/-- The fields of `InClosure` for which the operations (sums, multiples, derivatives, normally ordered products) are
nested at most `n` times. The proof of `inClosure_mutuallyLocal` uses induction on `n`. -/
private inductive InClosureN (G : StrongGeneratorsData 𝕜 V I) : ℕ → Parity → VField 𝕜 V → Prop
  | id : InClosureN G 0 Parity.even idField
  | zero (p : Parity) : InClosureN G 0 p 0
  | gen (i : I) : InClosureN G 0 (G.pG i) (G.gen i)
  | lift {n : ℕ} {p : Parity} {A : VField 𝕜 V} : InClosureN G n p A → InClosureN G (n + 1) p A
  | add {n : ℕ} {p : Parity} {A B : VField 𝕜 V} :
      InClosureN G n p A → InClosureN G n p B → InClosureN G (n + 1) p (A + B)
  | smul {n : ℕ} {p : Parity} (c : 𝕜) {A : VField 𝕜 V} :
      InClosureN G n p A → InClosureN G (n + 1) p (c • A)
  | deriv {n : ℕ} {p : Parity} {A : VField 𝕜 V} :
      InClosureN G n p A → InClosureN G (n + 1) p (derivField A)
  | normalOrder {n : ℕ} {p q : Parity} {A B : VField 𝕜 V} :
      InClosureN G n p A → InClosureN G n q B →
      InClosureN G (n + 1) (p + q) (normalOrderField p q A B)

private theorem inClosureN_mono {G : StrongGeneratorsData 𝕜 V I} {m n : ℕ} (hmn : m ≤ n)
    {p : Parity} {A : VField 𝕜 V} (h : InClosureN G m p A) : InClosureN G n p A := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact InClosureN.lift ih

private theorem inClosure_exists_height {G : StrongGeneratorsData 𝕜 V I} {p : Parity} {A : VField 𝕜 V}
    (h : G.InClosure p A) : ∃ n : ℕ, InClosureN G n p A := by
  induction h with
  | id => exact ⟨0, InClosureN.id⟩
  | zero p => exact ⟨0, InClosureN.zero p⟩
  | gen i => exact ⟨0, InClosureN.gen i⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨n₁, h₁⟩ := ih1; obtain ⟨n₂, h₂⟩ := ih2
    exact ⟨max n₁ n₂ + 1,
      InClosureN.add (inClosureN_mono (le_max_left _ _) h₁) (inClosureN_mono (le_max_right _ _) h₂)⟩
  | smul c _ ih =>
    obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, InClosureN.smul c hn⟩
  | deriv _ ih =>
    obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, InClosureN.deriv hn⟩
  | normalOrder _ _ ih1 ih2 =>
    obtain ⟨n₁, h₁⟩ := ih1; obtain ⟨n₂, h₂⟩ := ih2
    exact ⟨max n₁ n₂ + 1,
      InClosureN.normalOrder (inClosureN_mono (le_max_left _ _) h₁)
        (inClosureN_mono (le_max_right _ _) h₂)⟩

/-- Any two fields of the closure (`InClosure`) are local for their parities, by Dong's lemma. -/
theorem inClosure_mutuallyLocal {p q : Parity} {A B : VField 𝕜 V}
    (hA : G.InClosure p A) (hB : G.InClosure q B) : MutuallyLocal p q A B := by
  have hlevel : ∀ n : ℕ, ∀ {p q : Parity} {A B : VField 𝕜 V},
      InClosureN G n p A → InClosureN G n q B → MutuallyLocal p q A B := by
    intro n
    induction n with
    | zero =>
      intro p q A B hA hB
      cases hA with
      | id => exact mutuallyLocal_id_left q B
      | zero p => exact mutuallyLocal_zero_left p q B
      | gen i =>
        cases hB with
        | id => exact mutuallyLocal_symm (mutuallyLocal_id_left _ _)
        | zero q => exact mutuallyLocal_symm (mutuallyLocal_zero_left _ _ _)
        | gen j => exact G.gen_local i j
    | succ n ih =>
      -- First let `A` belong to `InClosureN (n + 1)` and `B` to `InClosureN n`.
      have hleft : ∀ {p q : Parity} {A B : VField 𝕜 V},
          InClosureN G (n + 1) p A → InClosureN G n q B → MutuallyLocal p q A B := by
        intro p q A B hA hB
        cases hA with
        | lift hA' => exact ih hA' hB
        | add h1 h2 => exact mutuallyLocal_add_left (ih h1 hB) (ih h2 hB)
        | smul c h1 => exact mutuallyLocal_smul_left c (ih h1 hB)
        | deriv h1 => exact mutuallyLocal_deriv_left (ih h1 hB)
        | normalOrder h1 h2 => exact dongs_lemma (-1) (ih h1 h2) (ih h1 hB) (ih h2 hB)
      -- Then let both fields belong to `InClosureN (n + 1)`.
      intro p q A B hA hB
      cases hB with
      | lift hB' => exact hleft hA hB'
      | add h1 h2 =>
        exact mutuallyLocal_symm
          (mutuallyLocal_add_left (mutuallyLocal_symm (hleft hA h1))
            (mutuallyLocal_symm (hleft hA h2)))
      | smul c h1 =>
        exact mutuallyLocal_symm (mutuallyLocal_smul_left c (mutuallyLocal_symm (hleft hA h1)))
      | deriv h1 =>
        exact mutuallyLocal_symm (mutuallyLocal_deriv_left (mutuallyLocal_symm (hleft hA h1)))
      | normalOrder h1 h2 =>
        exact mutuallyLocal_symm
          (dongs_lemma (-1) (ih h1 h2)
            (mutuallyLocal_symm (hleft hA h1)) (mutuallyLocal_symm (hleft hA h2)))
  obtain ⟨n₁, h₁⟩ := inClosure_exists_height hA
  obtain ⟨n₂, h₂⟩ := inClosure_exists_height hB
  exact hlevel (max n₁ n₂) (inClosureN_mono (le_max_left _ _) h₁)
    (inClosureN_mono (le_max_right _ _) h₂)

/-- A field `A` of the closure (`InClosure`) with the parity `p` adds `p` to the parity: if `v` has the parity `q`, then
`A₍ₙ₎v` has the parity `p + q`, for all integers `n`. -/
theorem inClosure_homog {p : Parity} {A : VField 𝕜 V} (hA : G.InClosure p A) :
    ∀ (n : ℤ) (q : Parity) (v : V),
      G.space.proj (p + q) (A.mode n (G.space.proj q v)) = A.mode n (G.space.proj q v) := by
  induction hA with
  | id =>
    intro n q v
    by_cases hn : n = -1
    · subst hn; simp [G.space.proj_self]
    · simp [idField_ne n hn]
  | zero _ => intro _ _ _; simp
  | gen i => exact G.gen_homog i
  | add _ _ ih1 ih2 =>
    intro n q v
    simp only [add_mode, LinearMap.add_apply, map_add, ih1 n q v, ih2 n q v]
  | smul c _ ih =>
    intro n q v
    simp only [smul_mode, LinearMap.smul_apply, map_smul, ih n q v]
  | deriv _ ih =>
    intro n q v
    simp only [derivField_mode, map_smul, ih (n - 1) q v]
  | @normalOrder p₁ p₂ A B _ _ ih1 ih2 =>
    intro n q v
    rw [normalOrderField_mode]
    obtain ⟨N₁, hN₁⟩ := B.trunc (G.space.proj q v)
    obtain ⟨N₂, hN₂⟩ := A.trunc (G.space.proj q v)
    let M := max (Int.toNat (max ((N₁ : ℤ) - n) 0)) N₂
    rw [finiteSum_eq_sum_range (N := M) (fun j hj => by
      rw [hN₁ (n + j) (by omega), hN₂ j (by omega), map_zero, map_zero, smul_zero, add_zero]),
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul]
    congr 1
    · rw [← ih2 (n + j) q v, Parity.add_assoc, ih1 (-1 - j) (p₂ + q) _]
    · congr 1
      rw [← ih1 j q v, show p₁ + p₂ + q = p₂ + (p₁ + q) by cases p₁ <;> cases p₂ <;> cases q <;> rfl,
        ih2 (n - 1 - j) (p₁ + q) _]

/-- Every field `A` of the closure (`InClosure`) satisfies `A₍ₙ₎|0⟩ = 0` for all `n ≥ 0`. -/
theorem inClosure_vac_nonneg {p : Parity} {A : VField 𝕜 V} (hA : G.InClosure p A) :
    ∀ n : ℤ, 0 ≤ n → A.mode n G.space.vac = 0 := by
  induction hA with
  | id => intro n hn; exact idField_ne n (by omega) G.space.vac
  | zero _ => intro _ _; rfl
  | gen i => exact G.gen_vac_nonneg i
  | add _ _ ih1 ih2 =>
    intro n hn; rw [add_mode, LinearMap.add_apply, ih1 n hn, ih2 n hn, add_zero]
  | smul c _ ih =>
    intro n hn; rw [smul_mode, LinearMap.smul_apply, ih n hn, smul_zero]
  | deriv _ ih =>
    intro n hn
    rw [derivField_mode]
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [ih (n - 1) (by omega), smul_zero]
  | normalOrder _ _ ih1 ih2 =>
    intro n hn
    rw [normalOrderField_mode]
    apply finiteSum_eq_zero
    intro j
    rw [ih2 (n + j) (by omega), ih1 (j : ℤ) (Int.natCast_nonneg j), map_zero, map_zero,
      smul_zero, add_zero]

/-- Every field `A` of the closure (`InClosure`) satisfies `[T, A₍ₙ₎] = -n A₍ₙ₋₁₎` for all integers `n`. -/
theorem inClosure_T_comm {p : Parity} {A : VField 𝕜 V} (hA : G.InClosure p A) :
    ∀ (n : ℤ) (v : V),
      G.space.T (A.mode n v) - A.mode n (G.space.T v) = -(n : 𝕜) • A.mode (n - 1) v := by
  induction hA with
  | id =>
    intro n v
    by_cases h1 : n = -1
    · subst h1
      rw [idField_neg_one, idField_neg_one, idField_ne (-1 - 1) (by omega), sub_self, smul_zero]
    · by_cases h0 : n = 0
      · subst h0; simp [idField_ne 0 (by omega)]
      · simp [idField_ne n h1, idField_ne (n - 1) (by omega)]
  | zero _ => intro _ _; simp
  | gen i => exact G.gen_T i
  | @add p' A₁ A₂ _ _ ih1 ih2 =>
    intro n v
    simp only [add_mode, LinearMap.add_apply, map_add, smul_add]
    rw [show (G.space.T (A₁.mode n v) + G.space.T (A₂.mode n v)) -
          (A₁.mode n (G.space.T v) + A₂.mode n (G.space.T v)) =
        (G.space.T (A₁.mode n v) - A₁.mode n (G.space.T v)) +
        (G.space.T (A₂.mode n v) - A₂.mode n (G.space.T v)) by abel, ih1 n v, ih2 n v]
  | smul c _ ih =>
    intro n v
    simp only [smul_mode, LinearMap.smul_apply, map_smul, ← smul_sub, ih n v, smul_comm c]
  | deriv _ ih =>
    intro n v
    simp only [derivField_mode, map_smul, ← smul_sub, ih (n - 1) v, smul_comm (-(n : 𝕜))]
  | @normalOrder p₁ p₂ A B _ _ ih1 ih2 =>
    intro n v
    rw [normalOrderField_mode, normalOrderField_mode, normalOrderField_mode]
    obtain ⟨N1v, hN1v⟩ := B.trunc v
    obtain ⟨N1T, hN1T⟩ := B.trunc (G.space.T v)
    obtain ⟨N2v, hN2v⟩ := A.trunc v
    obtain ⟨N2T, hN2T⟩ := A.trunc (G.space.T v)
    let M : ℕ := max (max (Int.toNat (max ((N1v : ℤ) - (n - 1)) 0))
      (Int.toNat (max ((N1T : ℤ) - n) 0))) (max N2v N2T) + 1
    have hsum_eq : ∀ (m : ℤ) (x : V) (hB : ∀ j : ℕ, M ≤ j → B.mode (m + j) x = 0)
        (hA : ∀ j : ℕ, M ≤ j → A.mode j x = 0),
        finiteSum (fun j => A.mode (-1 - j) (B.mode (m + j) x) +
          Parity.koszulSign 𝕜 p₁ p₂ • B.mode (m - 1 - j) (A.mode j x)) =
        (∑ j ∈ Finset.range (M + 1), A.mode (-1 - j) (B.mode (m + j) x)) +
          Parity.koszulSign 𝕜 p₁ p₂ • ∑ j ∈ Finset.range (M + 1), B.mode (m - 1 - j) (A.mode j x) := by
      intro m x hB hA
      rw [finiteSum_eq_sum_range (N := M + 1) (fun j hj => by
        rw [hB j (by omega), hA j (by omega), map_zero, map_zero, smul_zero, add_zero]),
        Finset.sum_add_distrib, Finset.smul_sum]
    rw [hsum_eq n v (fun j hj => hN1v (n + j) (by omega)) (fun j hj => hN2v j (by omega)),
      hsum_eq n (G.space.T v) (fun j hj => hN1T (n + j) (by omega)) (fun j hj => hN2T j (by omega)),
      hsum_eq (n - 1) v (fun j hj => hN1v (n - 1 + j) (by omega)) (fun j hj => hN2v j (by omega)),
      map_add, map_smul, smul_add]
    -- The two sums, one with the products `A B` and one with the products `B A`, are treated separately.
    have hpart1 :
        G.space.T (∑ j ∈ Finset.range (M + 1), A.mode (-1 - j) (B.mode (n + j) v)) -
          ∑ j ∈ Finset.range (M + 1), A.mode (-1 - j) (B.mode (n + j) (G.space.T v)) =
        -(n : 𝕜) • ∑ j ∈ Finset.range (M + 1), A.mode (-1 - j) (B.mode (n - 1 + j) v) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range (M + 1),
          G.space.T (A.mode (-1 - j) (B.mode (n + j) v)) -
            A.mode (-1 - j) (B.mode (n + j) (G.space.T v)) =
          ((j + 1 : ℕ) : 𝕜) • A.mode (-1 - (j + 1 : ℕ)) (B.mode (n - 1 + (j + 1 : ℕ)) v) -
            ((n + j : ℤ) : 𝕜) • A.mode (-1 - j) (B.mode (n - 1 + j) v) := by
        intro j _
        have hstep1 := ih1 (-1 - j) (B.mode (n + j) v)
        have hstep2 := congrArg (A.mode (-1 - j)) (ih2 (n + j) v)
        rw [map_sub, map_smul] at hstep2
        have hcomb : G.space.T (A.mode (-1 - j) (B.mode (n + j) v)) -
            A.mode (-1 - j) (B.mode (n + j) (G.space.T v)) =
          (G.space.T (A.mode (-1 - j) (B.mode (n + j) v)) -
            A.mode (-1 - j) (G.space.T (B.mode (n + j) v))) +
          (A.mode (-1 - j) (G.space.T (B.mode (n + j) v)) -
            A.mode (-1 - j) (B.mode (n + j) (G.space.T v))) := by abel
        rw [hcomb, hstep1, hstep2,
          show -((-1 - (j : ℤ) : ℤ) : 𝕜) = ((j + 1 : ℕ) : 𝕜) by push_cast; ring,
          show -1 - (j : ℤ) - 1 = -1 - ((j + 1 : ℕ) : ℤ) by omega,
          show n + (j : ℤ) - 1 = n - 1 + (j : ℤ) by omega,
          show n + (j : ℤ) = n - 1 + ((j + 1 : ℕ) : ℤ) by omega,
          neg_smul, ← sub_eq_add_neg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hshift :
          ∑ j ∈ Finset.range (M + 1),
            ((j + 1 : ℕ) : 𝕜) • A.mode (-1 - (j + 1 : ℕ)) (B.mode (n - 1 + (j + 1 : ℕ)) v) =
          ∑ j ∈ Finset.range (M + 1), (j : 𝕜) • A.mode (-1 - j) (B.mode (n - 1 + j) v) := by
        rw [Finset.sum_range_succ, hN1v (n - 1 + (M + 1 : ℕ)) (by omega), map_zero, smul_zero,
          add_zero]
        conv_rhs =>
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_smul, add_zero]
      rw [hshift, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul]
      congr 1; push_cast; ring
    have hpart2 :
        G.space.T (∑ j ∈ Finset.range (M + 1), B.mode (n - 1 - j) (A.mode j v)) -
          ∑ j ∈ Finset.range (M + 1), B.mode (n - 1 - j) (A.mode j (G.space.T v)) =
        -(n : 𝕜) • ∑ j ∈ Finset.range (M + 1), B.mode (n - 1 - 1 - j) (A.mode j v) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range (M + 1),
          G.space.T (B.mode (n - 1 - j) (A.mode j v)) -
            B.mode (n - 1 - j) (A.mode j (G.space.T v)) =
          -((n - 1 - j : ℤ) : 𝕜) • B.mode (n - 1 - 1 - j) (A.mode j v) -
            (j : 𝕜) • B.mode (n - 1 - j) (A.mode ((j : ℤ) - 1) v) := by
        intro j _
        have hstep1 := ih2 (n - 1 - j) (A.mode j v)
        have hstep2 := congrArg (B.mode (n - 1 - j)) (ih1 j v)
        rw [map_sub, map_smul] at hstep2
        have hcomb : G.space.T (B.mode (n - 1 - j) (A.mode j v)) -
            B.mode (n - 1 - j) (A.mode j (G.space.T v)) =
          (G.space.T (B.mode (n - 1 - j) (A.mode j v)) -
            B.mode (n - 1 - j) (G.space.T (A.mode j v))) +
          (B.mode (n - 1 - j) (G.space.T (A.mode j v)) -
            B.mode (n - 1 - j) (A.mode j (G.space.T v))) := by abel
        rw [hcomb, hstep1, hstep2, Int.cast_natCast,
          show n - 1 - (j : ℤ) - 1 = n - 1 - 1 - (j : ℤ) by omega]
        simp only [neg_smul, ← sub_eq_add_neg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hshift :
          ∑ j ∈ Finset.range (M + 1), (j : 𝕜) • B.mode (n - 1 - j) (A.mode ((j : ℤ) - 1) v) =
          ∑ j ∈ Finset.range (M + 1), ((j + 1 : ℕ) : 𝕜) • B.mode (n - 1 - 1 - j) (A.mode j v) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_smul, add_zero]
        conv_rhs =>
          rw [Finset.sum_range_succ, hN2v M (by omega), map_zero, smul_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show n - 1 - ((j + 1 : ℕ) : ℤ) = n - 1 - 1 - (j : ℤ) by omega,
          show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega]
      rw [hshift, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul]
      congr 1; push_cast; ring
    have hrearr :
        (G.space.T (∑ j ∈ Finset.range (M + 1), A.mode (-1 - j) (B.mode (n + j) v)) +
          Parity.koszulSign 𝕜 p₁ p₂ •
            G.space.T (∑ j ∈ Finset.range (M + 1), B.mode (n - 1 - j) (A.mode j v))) -
        ((∑ j ∈ Finset.range (M + 1), A.mode (-1 - j) (B.mode (n + j) (G.space.T v))) +
          Parity.koszulSign 𝕜 p₁ p₂ •
            ∑ j ∈ Finset.range (M + 1), B.mode (n - 1 - j) (A.mode j (G.space.T v))) =
        (G.space.T (∑ j ∈ Finset.range (M + 1), A.mode (-1 - j) (B.mode (n + j) v)) -
          ∑ j ∈ Finset.range (M + 1), A.mode (-1 - j) (B.mode (n + j) (G.space.T v))) +
        Parity.koszulSign 𝕜 p₁ p₂ •
          (G.space.T (∑ j ∈ Finset.range (M + 1), B.mode (n - 1 - j) (A.mode j v)) -
            ∑ j ∈ Finset.range (M + 1), B.mode (n - 1 - j) (A.mode j (G.space.T v))) := by
      rw [smul_sub]; abel
    rw [hrearr, hpart1, hpart2, smul_comm (Parity.koszulSign 𝕜 p₁ p₂)]

/-- The operator `T` corresponds to the derivative of fields: `T(A₍₋₁₎|0⟩) = (∂A)₍₋₁₎|0⟩` for every field `A` of the
closure (`InClosure`). -/
theorem inClosure_T_eval {p : Parity} {A : VField 𝕜 V} (hA : G.InClosure p A) :
    G.space.T (A.mode (-1) G.space.vac) = (derivField A).mode (-1) G.space.vac := by
  have h := G.inClosure_T_comm hA (-1) G.space.vac
  rw [G.space.T_vac, map_zero, sub_zero] at h
  exact h

/-- The powers of `T`: `Tʳ(A₍₋₁₎|0⟩) = r! A₍₋₁₋ᵣ₎|0⟩` for every field `A` of the closure (`InClosure`) and all
`r ≥ 0`. -/
theorem inClosure_iter_T_eval {p : Parity} {A : VField 𝕜 V} (hA : G.InClosure p A) (r : ℕ) :
    (G.space.T^[r]) (A.mode (-1) G.space.vac) = (r.factorial : 𝕜) • A.mode (-1 - r) G.space.vac := by
  have hiter : ∀ k : ℕ, (G.space.T^[k]) (A.mode (-1) G.space.vac) =
      ((derivField^[k]) A).mode (-1) G.space.vac := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        G.inClosure_T_eval (hA.iter_deriv k)]
  rw [hiter r, iter_derivField_neg_one]

/-- Two fields `A` and `B` of the closure (`InClosure`) with the same parity are equal if `A₍₋₁₎|0⟩ = B₍₋₁₎|0⟩`. This
follows from Goddard's uniqueness theorem (`VField.goddard_uniqueness`). -/
theorem inClosure_unique {p : Parity} {A B : VField 𝕜 V}
    (hA : G.InClosure p A) (hB : G.InClosure p B)
    (heq : A.mode (-1) G.space.vac = B.mode (-1) G.space.vac) : A = B := by
  apply sub_eq_zero.mp
  have hC : G.InClosure p (A - B) := hA.sub hB
  have hvac0 : ∀ n : ℤ, (A - B).mode n G.space.vac = 0 := by
    intro n
    by_cases hn : 0 ≤ n
    · exact G.inClosure_vac_nonneg hC n hn
    · let r : ℕ := Int.toNat (-1 - n)
      have hr : n = -1 - (r : ℤ) := by omega
      rw [hr]
      have hT := G.inClosure_iter_T_eval hC r
      have h0 : (A - B).mode (-1) G.space.vac = 0 := by
        change A.mode (-1) G.space.vac - B.mode (-1) G.space.vac = 0
        exact sub_eq_zero.mpr heq
      rw [h0, Function.iterate_fixed (map_zero G.space.T)] at hT
      have hmul := congrArg (fun v : V => invFact 𝕜 r • v) hT.symm
      rw [smul_smul, invFact_mul_fact, one_smul, smul_zero] at hmul
      exact hmul
  have hspan_all : Submodule.span 𝕜 { v : V | ∃ (l : List (I × ℤ)),
      v = l.foldr (fun im w => (G.gen im.1).mode im.2 w) G.space.vac } = ⊤ :=
    eq_top_iff.mpr (le_trans (eq_top_iff.mp G.gen_span)
      (Submodule.span_mono fun v ⟨l, _, hv⟩ => ⟨l, hv⟩))
  exact goddard_uniqueness G.space.vac p (A - B) G.pG G.gen hvac0
    (fun i => G.inClosure_mutuallyLocal hC (InClosure.gen i)) hspan_all

/-- The vector of a normally ordered product: `(A₍₋₁₎B)₍₋₁₎|0⟩ = A₍₋₁₎(B₍₋₁₎|0⟩)` for two fields `A` and `B` of the
closure (`InClosure`). -/
theorem normalOrder_eval_vac {p q : Parity} {A B : VField 𝕜 V}
    (hA : G.InClosure p A) (hB : G.InClosure q B) :
    (normalOrderField p q A B).mode (-1) G.space.vac =
      A.mode (-1) (B.mode (-1) G.space.vac) := by
  rw [normalOrderField_mode, finiteSum_eq_sum_range (N := 1) (fun j hj => by
    have hj1 : 1 ≤ j := hj
    rw [G.inClosure_vac_nonneg hB (-1 + j) (by omega),
      G.inClosure_vac_nonneg hA (j : ℤ) (Int.natCast_nonneg j),
      map_zero, map_zero, smul_zero, add_zero])]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero, add_zero,
    G.inClosure_vac_nonneg hA 0 (le_refl 0), map_zero, smul_zero]

/-- Every even and every odd vector comes from a field: for every parity `p` and every vector `v` there is a field `A`
of the closure (`InClosure`) with the parity `p` such that `A₍₋₁₎|0⟩` is the part `proj p v` of `v` with this
parity. -/
theorem inClosure_surj (p : Parity) (v : V) :
    ∃ A : VField 𝕜 V, G.InClosure p A ∧ A.mode (-1) G.space.vac = G.space.proj p v := by
  -- The vectors `A₍₋₁₎|0⟩ + B₍₋₁₎|0⟩` with an even field `A` and an odd field `B` of the closure form a submodule `W`.
  -- It is stable under the modes of the fields `gen i` with negative index, so it is equal to `V`.
  let W : Submodule 𝕜 V :=
    { carrier := { x : V | ∃ (Ae Ao : VField 𝕜 V),
        G.InClosure Parity.even Ae ∧ G.InClosure Parity.odd Ao ∧
        x = Ae.mode (-1) G.space.vac + Ao.mode (-1) G.space.vac }
      zero_mem' := ⟨0, 0, InClosure.zero _, InClosure.zero _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨Ae₁, Ao₁, he₁, ho₁, rfl⟩ ⟨Ae₂, Ao₂, he₂, ho₂, rfl⟩
        refine ⟨Ae₁ + Ae₂, Ao₁ + Ao₂, he₁.add he₂, ho₁.add ho₂, ?_⟩
        simp only [add_mode, LinearMap.add_apply]; abel
      smul_mem' := by
        rintro c _ ⟨Ae, Ao, he, ho, rfl⟩
        refine ⟨c • Ae, c • Ao, he.smul c, ho.smul c, ?_⟩
        simp only [smul_mode, LinearMap.smul_apply, smul_add] }
  have hgen_closed : ∀ (i : I) (m : ℤ), m < 0 → ∀ x ∈ W, (G.gen i).mode m x ∈ W := by
    intro i m hm x ⟨Ae, Ao, he, ho, hx⟩
    let r : ℕ := Int.toNat (-1 - m)
    have hr : m = -1 - (r : ℤ) := by omega
    rw [hx, map_add, hr]
    have hpiece : ∀ {q : Parity} {A : VField 𝕜 V} (hA : G.InClosure q A),
        (G.gen i).mode (-1 - r) (A.mode (-1) G.space.vac) ∈ W := by
      intro q A hA
      let F : VField 𝕜 V :=
        invFact 𝕜 r • normalOrderField (G.pG i) q ((derivField^[r]) (G.gen i)) A
      have hF : G.InClosure (G.pG i + q) F :=
        InClosure.smul _ (InClosure.normalOrder ((InClosure.gen i).iter_deriv r) hA)
      have hFeval : F.mode (-1) G.space.vac = (G.gen i).mode (-1 - r) (A.mode (-1) G.space.vac) := by
        dsimp only [F]
        rw [smul_mode, LinearMap.smul_apply,
          G.normalOrder_eval_vac ((InClosure.gen i).iter_deriv r) hA,
          iter_derivField_neg_one, smul_smul, invFact_mul_fact, one_smul]
      cases hpar : G.pG i + q with
      | even =>
        rw [hpar] at hF
        exact ⟨F, 0, hF, InClosure.zero _, by simp [hFeval]⟩
      | odd =>
        rw [hpar] at hF
        exact ⟨0, F, InClosure.zero _, hF, by simp [hFeval]⟩
    exact W.add_mem (hpiece he) (hpiece ho)
  have hWtop : W = ⊤ := by
    rw [eq_top_iff, ← G.gen_span, Submodule.span_le]
    rintro x ⟨l, hl, rfl⟩
    induction l with
    | nil => exact ⟨idField, 0, InClosure.id, InClosure.zero _, by simp⟩
    | cons im l ih =>
      exact hgen_closed im.1 im.2 (hl im List.mem_cons_self) _
        (ih fun q hq => hl q (List.mem_cons_of_mem im hq))
  have hv : v ∈ W := by rw [hWtop]; trivial
  obtain ⟨Ae, Ao, he, ho, hv_eq⟩ := hv
  have he_hom : G.space.proj Parity.even (Ae.mode (-1) G.space.vac) = Ae.mode (-1) G.space.vac := by
    have h := G.inClosure_homog he (-1) Parity.even G.space.vac
    rwa [G.space.proj_vac, Parity.even_add] at h
  have ho_hom : G.space.proj Parity.odd (Ao.mode (-1) G.space.vac) = Ao.mode (-1) G.space.vac := by
    have h := G.inClosure_homog ho (-1) Parity.even G.space.vac
    rwa [G.space.proj_vac, Parity.add_even] at h
  cases p with
  | even =>
    refine ⟨Ae, he, ?_⟩
    rw [hv_eq, map_add, he_hom, G.space.proj_eq_zero_of_homog (by decide) ho_hom, add_zero]
  | odd =>
    refine ⟨Ao, ho, ?_⟩
    rw [hv_eq, map_add, ho_hom, G.space.proj_eq_zero_of_homog (by decide) he_hom, zero_add]

/-- The field `A` of the closure (`InClosure`) with the parity `p` for which `A₍₋₁₎|0⟩` is the part `proj p v` of `v`
with this parity. It exists by `inClosure_surj`, and it is unique by `inClosure_unique`. -/
def fieldHom (p : Parity) (v : V) : VField 𝕜 V :=
  Classical.choose (G.inClosure_surj p v)

theorem fieldHom_inClosure (p : Parity) (v : V) : G.InClosure p (G.fieldHom p v) :=
  (Classical.choose_spec (G.inClosure_surj p v)).1

theorem fieldHom_eval (p : Parity) (v : V) :
    (G.fieldHom p v).mode (-1) G.space.vac = G.space.proj p v :=
  (Classical.choose_spec (G.inClosure_surj p v)).2

theorem fieldHom_eq_of_inClosure {p : Parity} {A : VField 𝕜 V} {v : V}
    (hA : G.InClosure p A) (hv : A.mode (-1) G.space.vac = G.space.proj p v) :
    G.fieldHom p v = A :=
  G.inClosure_unique (G.fieldHom_inClosure p v) hA (by rw [G.fieldHom_eval, hv])

/-- The field `Y(v,z)` of a vector `v` in the reconstructed vertex superalgebra: the sum of the fields (`fieldHom`) of
the even and of the odd part of `v`. -/
def field (v : V) : VField 𝕜 V :=
  G.fieldHom Parity.even v + G.fieldHom Parity.odd v

theorem field_eq_of_inClosure {p : Parity} {A : VField 𝕜 V} (hA : G.InClosure p A) :
    G.field (A.mode (-1) G.space.vac) = A := by
  have hhom : G.space.proj p (A.mode (-1) G.space.vac) = A.mode (-1) G.space.vac := by
    have h := G.inClosure_homog hA (-1) Parity.even G.space.vac
    rwa [G.space.proj_vac, Parity.add_even] at h
  dsimp only [field]
  cases p with
  | even =>
    have he := G.fieldHom_eq_of_inClosure hA hhom.symm
    have hzero : G.space.proj Parity.odd (A.mode (-1) G.space.vac) = 0 :=
      G.space.proj_eq_zero_of_homog (p := Parity.odd) (q := Parity.even) (by decide) hhom
    have ho := G.fieldHom_eq_of_inClosure (v := A.mode (-1) G.space.vac)
      (InClosure.zero Parity.odd) (by simp [hzero])
    rw [he, ho, add_zero]
  | odd =>
    have hzero : G.space.proj Parity.even (A.mode (-1) G.space.vac) = 0 :=
      G.space.proj_eq_zero_of_homog (p := Parity.even) (q := Parity.odd) (by decide) hhom
    have he := G.fieldHom_eq_of_inClosure (v := A.mode (-1) G.space.vac)
      (InClosure.zero Parity.even) (by simp [hzero])
    have ho := G.fieldHom_eq_of_inClosure hA hhom.symm
    rw [he, ho, zero_add]

theorem field_homog_inClosure {p : Parity} {v : V} (hv : G.space.proj p v = v) :
    G.InClosure p (G.field v) := by
  dsimp only [field]
  cases p with
  | even =>
    have hzero : G.space.proj Parity.odd v = 0 :=
      G.space.proj_eq_zero_of_homog (p := Parity.odd) (q := Parity.even) (by decide) hv
    have ho := G.fieldHom_eq_of_inClosure (v := v) (InClosure.zero Parity.odd) (by simp [hzero])
    rw [ho, add_zero]
    exact G.fieldHom_inClosure Parity.even v
  | odd =>
    have hzero : G.space.proj Parity.even v = 0 :=
      G.space.proj_eq_zero_of_homog (p := Parity.even) (q := Parity.odd) (by decide) hv
    have he := G.fieldHom_eq_of_inClosure (v := v) (InClosure.zero Parity.even) (by simp [hzero])
    rw [he, zero_add]
    exact G.fieldHom_inClosure Parity.odd v

theorem field_add (v w : V) : G.field (v + w) = G.field v + G.field w := by
  have hp : ∀ p : Parity, G.fieldHom p (v + w) = G.fieldHom p v + G.fieldHom p w := fun p =>
    G.fieldHom_eq_of_inClosure ((G.fieldHom_inClosure p v).add (G.fieldHom_inClosure p w))
      (by simp [G.fieldHom_eval, map_add])
  simp only [field, hp Parity.even, hp Parity.odd]
  abel

theorem field_smul (c : 𝕜) (v : V) : G.field (c • v) = c • G.field v := by
  have hp : ∀ p : Parity, G.fieldHom p (c • v) = c • G.fieldHom p v := fun p =>
    G.fieldHom_eq_of_inClosure ((G.fieldHom_inClosure p v).smul c)
      (by simp [G.fieldHom_eval, map_smul])
  simp only [field, hp Parity.even, hp Parity.odd, smul_add]

theorem field_vac : G.field G.space.vac = idField := by
  simpa using G.field_eq_of_inClosure InClosure.id

theorem field_T (v : V) : G.field (G.space.T v) = derivField (G.field v) := by
  have hp : ∀ p : Parity, G.fieldHom p (G.space.T v) = derivField (G.fieldHom p v) := fun p =>
    G.fieldHom_eq_of_inClosure ((G.fieldHom_inClosure p v).deriv)
      (by rw [← G.inClosure_T_eval (G.fieldHom_inClosure p v), G.fieldHom_eval, G.space.proj_T])
  ext n w
  simp only [field, hp Parity.even, hp Parity.odd, add_mode, derivField_mode, LinearMap.add_apply,
    smul_add]

theorem field_gen (i : I) : G.field ((G.gen i).mode (-1) G.space.vac) = G.gen i :=
  G.field_eq_of_inClosure (InClosure.gen i)

/-- The product `a₍ₙ₎b` of two vectors for an integer `n`: the mode with the index `n` of the field of `a` (`field`),
applied to `b`. It is bilinear in `a` and `b`. -/
def fieldProd (n : ℤ) : V →ₗ[𝕜] V →ₗ[𝕜] V where
  toFun a := (G.field a).mode n
  map_add' a b := by rw [G.field_add]; rfl
  map_smul' c a := by rw [G.field_smul]; rfl

@[simp]
theorem fieldProd_apply (n : ℤ) (a b : V) : G.fieldProd n a b = (G.field a).mode n b := rfl

/-- The reconstruction theorem. The data `G` define a vertex superalgebra on `V` with the parity, the vacuum and the
operator `T` of `G.space`. The field of the vector `Gᵢ₍₋₁₎|0⟩` is the given field `Gᵢ` (`reconstruct_prod_gen`). -/
@[instance_reducible]
def reconstruct : VertexSuperAlgebra 𝕜 V :=
  VertexSuperAlgebra.ofLocality
    { proj := G.space.proj
      proj_add := G.space.proj_add
      proj_comp := G.space.proj_comp
      vac := G.space.vac
      proj_vac := G.space.proj_vac
      T := G.space.T
      proj_T := G.space.proj_T
      T_vac := G.space.T_vac
      prod := G.fieldProd
      proj_prod := fun n p q a b => by
        rw [fieldProd_apply]
        exact G.inClosure_homog (G.field_homog_inClosure (G.space.proj_self p a)) n q b
      truncation := fun a b => (G.field a).trunc b
      vac_neg_one := fun b => by
        rw [fieldProd_apply, G.field_vac, idField_neg_one]
      vac_prod_ne := fun n b hn => by
        rw [fieldProd_apply, G.field_vac, idField_ne n hn]
      prod_vac_neg_one := fun a => by
        rw [fieldProd_apply]
        change (G.fieldHom Parity.even a + G.fieldHom Parity.odd a).mode (-1) G.space.vac = a
        simp only [add_mode, LinearMap.add_apply, G.fieldHom_eval, G.space.proj_add]
      prod_vac_nonneg := fun n a hn => by
        rw [fieldProd_apply]
        change (G.fieldHom Parity.even a + G.fieldHom Parity.odd a).mode n G.space.vac = 0
        simp only [add_mode, LinearMap.add_apply,
          G.inClosure_vac_nonneg (G.fieldHom_inClosure Parity.even a) n hn,
          G.inClosure_vac_nonneg (G.fieldHom_inClosure Parity.odd a) n hn, add_zero]
      prod_T_left := fun n a b => by
        rw [fieldProd_apply, G.field_T, derivField_mode, fieldProd_apply]
      T_prod := fun n a b => by
        rw [fieldProd_apply, fieldProd_apply, fieldProd_apply, G.field_T, derivField_mode]
        have hce := G.inClosure_T_comm (G.fieldHom_inClosure Parity.even a) n b
        have hco := G.inClosure_T_comm (G.fieldHom_inClosure Parity.odd a) n b
        have htot : G.space.T ((G.field a).mode n b) - (G.field a).mode n (G.space.T b) =
            -(n : 𝕜) • (G.field a).mode (n - 1) b := by
          simp only [field, add_mode, LinearMap.add_apply, map_add, smul_add]
          rw [show (G.space.T ((G.fieldHom Parity.even a).mode n b) +
                G.space.T ((G.fieldHom Parity.odd a).mode n b)) -
                ((G.fieldHom Parity.even a).mode n (G.space.T b) +
                (G.fieldHom Parity.odd a).mode n (G.space.T b)) =
              (G.space.T ((G.fieldHom Parity.even a).mode n b) -
                (G.fieldHom Parity.even a).mode n (G.space.T b)) +
              (G.space.T ((G.fieldHom Parity.odd a).mode n b) -
                (G.fieldHom Parity.odd a).mode n (G.space.T b)) by abel, hce, hco]
        exact eq_add_of_sub_eq htot
      locality := fun {p q a b} ha hb => by
        obtain ⟨N, hN⟩ := G.inClosure_mutuallyLocal
          (G.field_homog_inClosure ha) (G.field_homog_inClosure hb)
        refine ⟨N, fun m n c => ?_⟩
        simpa only [fieldProd_apply] using hN m n c }

/-- In the vertex superalgebra of the reconstruction theorem (`reconstruct`) the field of the vector `Gᵢ₍₋₁₎|0⟩` is the
given field `Gᵢ`: `(Gᵢ₍₋₁₎|0⟩)₍ₙ₎v = Gᵢ₍ₙ₎v` for all vectors `v` and all integers `n`. -/
theorem reconstruct_prod_gen (i : I) (n : ℤ) (v : V) :
    @VertexSuperAlgebra.prod 𝕜 V _ _ _ _ G.reconstruct n ((G.gen i).mode (-1) G.space.vac) v =
      (G.gen i).mode n v := by
  change (G.field ((G.gen i).mode (-1) G.space.vac)).mode n v = _
  rw [G.field_gen]

/-- If the odd part of `V` is zero, the vertex superalgebra of the reconstruction theorem (`reconstruct`) is a vertex
algebra. -/
@[instance_reducible]
def reconstructEven (hodd : ∀ v : V, G.space.proj Parity.odd v = 0) : VertexAlgebra 𝕜 V :=
  { G.reconstruct with odd_eq_zero := hodd }

end StrongGeneratorsData

/-- A criterion for homomorphisms of vertex superalgebras. Let `f : V → W` be a linear map that preserves the parity and
the vacuum and commutes with `T`. Let `gᵢ` be vectors of `V` that are even or odd, and suppose that the words in
their modes, applied to the vacuum, span `V`. All modes are allowed in the words, not only those with negative
index. If `f(gᵢ₍ₙ₎v) = f(gᵢ)₍ₙ₎f(v)` for all `i`, all integers `n` and all vectors `v`, then `f` is a homomorphism. -/
def vertexAlgHom_of_generators {W I : Type*} [AddCommGroup W] [Module 𝕜 W]
    [VertexSuperAlgebra 𝕜 V] [VertexSuperAlgebra 𝕜 W]
    (f : V →ₗ[𝕜] W)
    (g : I → V) (pG : I → Parity)
    (hg_hom : ∀ i : I, VertexSuperAlgebra.proj (𝕜 := 𝕜) (pG i) (g i) = g i)
    (hproj : ∀ (p : Parity) (v : V), f (VertexSuperAlgebra.proj (𝕜 := 𝕜) p v) =
      VertexSuperAlgebra.proj (𝕜 := 𝕜) p (f v))
    (hvac : f (VertexSuperAlgebra.vac (𝕜 := 𝕜)) = VertexSuperAlgebra.vac (𝕜 := 𝕜))
    (hT : ∀ v : V, f (VertexSuperAlgebra.T (𝕜 := 𝕜) v) = VertexSuperAlgebra.T (𝕜 := 𝕜) (f v))
    (hgen : ∀ (i : I) (n : ℤ) (v : V),
      f (VertexSuperAlgebra.prod (𝕜 := 𝕜) n (g i) v) =
        VertexSuperAlgebra.prod (𝕜 := 𝕜) n (f (g i)) (f v))
    (hspan : Submodule.span 𝕜 { v : V | ∃ (l : List (I × ℤ)),
      v = l.foldr (fun im w => VertexSuperAlgebra.prod (𝕜 := 𝕜) im.2 (g im.1) w)
        (VertexSuperAlgebra.vac (𝕜 := 𝕜)) } = ⊤) :
    VertexAlgHom 𝕜 V W where
  toLinearMap := f
  map_proj' := hproj
  map_vac' := hvac
  map_T' := hT
  map_prod' := by
    -- The vectors `a` with `f(a₍ₙ₎b) = f(a)₍ₙ₎f(b)` for all `n` and `b` form a submodule `K`. It contains all words, so
    -- it is equal to `V`.
    let K : Submodule 𝕜 V :=
      { carrier := { a : V | ∀ (n : ℤ) (b : V),
          f (VertexSuperAlgebra.prod (𝕜 := 𝕜) n a b) =
            VertexSuperAlgebra.prod (𝕜 := 𝕜) n (f a) (f b) }
        zero_mem' := fun n b => by simp
        add_mem' := fun ha hb n b => by
          simp only [map_add, LinearMap.add_apply, ha n b, hb n b]
        smul_mem' := fun c _ ha n b => by
          simp only [map_smul, LinearMap.smul_apply, ha n b] }
    have hvac_mem : VertexSuperAlgebra.vac (𝕜 := 𝕜) ∈ K := by
      intro n b
      by_cases hn : n = -1
      · subst hn; rw [VertexSuperAlgebra.vac_neg_one, hvac, VertexSuperAlgebra.vac_neg_one]
      · rw [VertexSuperAlgebra.vac_prod_ne n b hn, map_zero, hvac,
          VertexSuperAlgebra.vac_prod_ne n (f b) hn]
    have hstep_hom : ∀ (i : I) (k : ℤ) (q : Parity) (x : V),
        VertexSuperAlgebra.proj (𝕜 := 𝕜) q x = x →
        x ∈ K → VertexSuperAlgebra.prod (𝕜 := 𝕜) k (g i) x ∈ K := by
      intro i k q x hxq hx n b
      have hB1 := VertexSuperAlgebra.borcherds (𝕜 := 𝕜) b 0 n k (hg_hom i) hxq
      have hB2 := VertexSuperAlgebra.borcherds (𝕜 := 𝕜) (f b) 0 n k
        (by rw [← hproj, hg_hom i]) (by rw [← hproj, hxq])
      -- For `m = 0` the left side of the Borcherds identity is the term `(gᵢ₍ₖ₎x)₍ₙ₎b` with `j = 0`.
      rw [finiteSum_eq_sum_range (N := 1) (fun j hj => by
        cases j with
        | zero => omega
        | succ j' => rw [Int.cast_zero, genChoose_zero_succ, zero_smul])] at hB1 hB2
      simp only [Finset.sum_range_one, Int.cast_zero, Nat.cast_zero, genChoose_zero_right,
        one_smul, zero_add, sub_zero, add_zero] at hB1 hB2
      rw [hB1, hgen i k x, hB2]
      -- Both sums are sums over `j < M`, with the same number `M`.
      obtain ⟨N1, hN1⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) x b
      obtain ⟨N2, hN2⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) (g i) b
      obtain ⟨N3, hN3⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) (f x) (f b)
      obtain ⟨N4, hN4⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) (f (g i)) (f b)
      let M : ℕ := max (max (Int.toNat (max ((N1 : ℤ) - n) 0)) N2)
        (max (Int.toNat (max ((N3 : ℤ) - n) 0)) N4)
      rw [finiteSum_eq_sum_range (N := M) (fun j hj => by
            rw [hN1 (n + j) (by omega), hN2 j (by omega), map_zero, map_zero, smul_zero,
              sub_self, smul_zero]),
        finiteSum_eq_sum_range (N := M) (fun j hj => by
            rw [hN3 (n + j) (by omega), hN4 j (by omega), map_zero, map_zero, smul_zero,
              sub_self, smul_zero]),
        map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_sub, map_smul, hgen i (k - j), hx (n + j), hx (n + k - j), hgen i j]
    -- Every word in the modes of the `gᵢ`, applied to the vacuum, is even or odd and belongs to `K`. Its parity is the
    -- sum of the parities `pG i` over the letters of the word.
    have hwords : ∀ l : List (I × ℤ),
        let w := l.foldr (fun im u => VertexSuperAlgebra.prod (𝕜 := 𝕜) im.2 (g im.1) u)
          (VertexSuperAlgebra.vac (𝕜 := 𝕜))
        let pw := l.foldr (fun im r => pG im.1 + r) Parity.even
        VertexSuperAlgebra.proj (𝕜 := 𝕜) pw w = w ∧ w ∈ K := by
      intro l
      induction l with
      | nil => exact ⟨VertexSuperAlgebra.proj_vac, hvac_mem⟩
      | cons im l ih =>
        refine ⟨VertexSuperAlgebra.isHomog_prod im.2 (hg_hom im.1) ih.1,
          hstep_hom im.1 im.2 _ _ ih.1 ih.2⟩
    have hKtop : K = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro a ⟨l, rfl⟩
      exact (hwords l).2
    intro n a b
    have ha : a ∈ K := by rw [hKtop]; trivial
    exact ha n b

end Reconstruction

end VertexAlgebraTools
