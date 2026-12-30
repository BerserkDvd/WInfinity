module

public import VertexAlgebraTools.Modules.SuperModules
public import VertexAlgebraTools.OperatorProducts.UniversalAlgebra

import Mathlib.Tactic.Module

/-!
# Modules over vertex superalgebras: spanning sets and generators

This file contains general statements on modules over a vertex superalgebra `V` in the sense of `VertexSuperModule`.

* `VertexSuperModule.ofSpan`: **the Borcherds identity can be checked on a spanning set.** Let the homogeneous vectors
  `g i` span `V`, and let operators `a₍ₙ₎` on a space be linear in `a`. If they satisfy the Borcherds identity for all
  pairs `g i`, `g j`, the truncation property for the vectors `g i`, and the vacuum axioms, then they define a module.
  The reason is that both sides of the identity are bilinear in the two elements of `V`.

The other statements are on modules over `V = Voa D`, where `D` is a list of linear operator products. The algebra `V`
is spanned by the vectors `a₁₍ₙ₁₎(a₂₍ₙ₂₎(⋯|0⟩))` with generators `aᵢ`. The modes of `a₍ₘ₎w` are sums of products of
modes of `a` and of `w`, so the following statements hold by induction on the number of the generators in such a vector
(`LinearOPE.Voa.mem_of_homog`).

* `VertexSuperModule.act_mem_of_gen`: a subspace that is stable under the modes of the generators is stable under all
  modes.
* `VertexSuperModule.map_act_of_gen`: a linear map between two modules that commutes with the modes of the generators
  commutes with all modes. The same is true on a subspace that is stable under the modes of the generators.
* `VertexSuperModule.ext_of_gen`: a module structure is determined by the modes of the generators.

The commutators of the modes of the generators are given by the operator products `D` (`VertexSuperModule.comm_gen`,
`VertexSuperModule.satisfies_gen`). So the universal property of the vacuum module of the mode algebra gives

* `VertexSuperModule.exists_vacuumMap`: **the universal property of the vacuum module.** Let `v₀` be a vector of a
  module over `Voa D` that is annihilated by the modes `a₍ₘ₎`, `m ≥ 0`, of the generators. Then there is a linear map
  from `Voa D` to the module that maps the vacuum to `v₀` and commutes with the modes of the generators.

*Source.* `exists_vacuumMap` is, for the algebras `Voa D`, Proposition 4.1.1 of H. Li, *Local systems of vertex
operators, vertex superalgebras and modules*, arXiv:hep-th/9406185v1, with the proof of Proposition 3.4 in his
*Symmetric invariant bilinear forms on vertex operator algebras*, J. Pure Appl. Algebra 96 (1994), 279–297.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-- **Induction with homogeneous vectors.** Let `N` be a subspace of `Voa D` that contains the vacuum. Assume that `N`
contains with a homogeneous vector `w` also the vectors `a₍ₘ₎w` for all generators `a` and all integers `m`. Then `N` is
the whole space. -/
theorem LinearOPE.Voa.mem_of_homog {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G}
    {N : Submodule R D.Voa} (h0 : VertexSuperAlgebra.vac (𝕜 := R) ∈ N)
    (h : ∀ a (m : ℤ) (q : Parity) (w : D.Voa), proj (𝕜 := R) q w = w → w ∈ N →
      prod (𝕜 := R) m (Voa.gen D a) w ∈ N) (x : D.Voa) : x ∈ N := by
  have key : (⊤ : Submodule R D.Voa) ≤ N := by
    rw [← Voa.span_word D, Submodule.span_le]
    rintro _ ⟨l, -, rfl⟩
    induction l with
    | nil => exact h0
    | cons y l ih =>
      rw [Voa.word_cons, ← Voa.prod_gen]
      exact h y.1 y.2 _ _ (Voa.word_homog D l) ih
  exact key Submodule.mem_top

namespace VertexSuperModule

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup M] [Module R M]

/-! ### The Borcherds identity on a spanning set -/

section Span

variable {ι : Type*} {g : ι → V} {par : ι → Parity} (hg : ∀ i, proj (𝕜 := R) (par i) (g i) = g i)
  (hspan : Submodule.span R (Set.range g) = ⊤)

include hg hspan in
/-- If homogeneous vectors `g i` span `V`, then every homogeneous vector is a linear combination of the vectors `g i` of
the same parity. -/
private theorem mem_span_of_homog {p : Parity} {a : V} (ha : proj (𝕜 := R) p a = a) :
    a ∈ Submodule.span R (g '' {i | par i = p}) := by
  have h : a ∈ (Submodule.span R (Set.range g)).map (proj (𝕜 := R) p) := ⟨a, hspan ▸ Submodule.mem_top, ha⟩
  rw [Submodule.map_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  by_cases hi : par i = p
  · subst hi
    rw [hg]
    exact Submodule.subset_span ⟨i, rfl, rfl⟩
  · rw [proj_eq_zero_of_homog (fun h => hi h.symm) (hg i)]
    exact zero_mem _

variable {act : ℤ → V →ₗ[R] Module.End R M} (ht : ∀ a v, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → act n a v = 0)

/-- The left side of the Borcherds identity as a bilinear map in `a` and `b`. -/
private def borcherdsLeft (v : M) (m n k : ℤ) : V →ₗ[R] V →ₗ[R] M :=
  have hs : ∀ a b, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → genChoose (m : R) j • act (m + n - j) (prod (𝕜 := R) (k + j) a b) v = 0 :=
    fun a b => by
      obtain ⟨N, h⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a b
      exact ⟨(N - k).toNat, fun j hj => by rw [h _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]⟩
  LinearMap.mk₂ R (fun a b => finiteSum fun j => genChoose (m : R) j • act (m + n - j) (prod (𝕜 := R) (k + j) a b) v)
    (fun a a' b => by simp only [← finiteSum_add (hs a b) (hs a' b), map_add, LinearMap.add_apply, smul_add])
    (fun r a b => by simp only [← finiteSum_smul r (hs a b), map_smul, LinearMap.smul_apply, smul_comm r])
    (fun a b b' => by simp only [← finiteSum_add (hs a b) (hs a b'), map_add, LinearMap.add_apply, smul_add])
    (fun r a b => by simp only [← finiteSum_smul r (hs a b), map_smul, LinearMap.smul_apply, smul_comm r])

/-- The right side of the Borcherds identity, with the sign `c`, as a bilinear map in `a` and `b`. -/
private def borcherdsRight (c : R) (v : M) (m n k : ℤ) : V →ₗ[R] V →ₗ[R] M :=
  have hs : ∀ a b, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ((-1 : R) ^ j * genChoose (k : R) j) •
      (act (m + k - j) a (act (n + j) b v) - c • act (n + k - j) b (act (m + j) a v)) = 0 := fun a b => by
    obtain ⟨N₁, h₁⟩ := ht b v
    obtain ⟨N₂, h₂⟩ := ht a v
    exact ⟨(N₁ - n).toNat + (N₂ - m).toNat, fun j hj => by
      rw [h₁ _ (by omega), h₂ _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]⟩
  LinearMap.mk₂ R (fun a b => finiteSum fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
      (act (m + k - j) a (act (n + j) b v) - c • act (n + k - j) b (act (m + j) a v)))
    (fun a a' b => by
      rw [← finiteSum_add (hs a b) (hs a' b)]
      refine finiteSum_congr fun j => ?_
      simp only [map_add, LinearMap.add_apply]
      module)
    (fun r a b => by
      rw [← finiteSum_smul r (hs a b)]
      refine finiteSum_congr fun j => ?_
      simp only [map_smul, LinearMap.smul_apply]
      module)
    (fun a b b' => by
      rw [← finiteSum_add (hs a b) (hs a b')]
      refine finiteSum_congr fun j => ?_
      simp only [map_add, LinearMap.add_apply]
      module)
    (fun r a b => by
      rw [← finiteSum_smul r (hs a b)]
      refine finiteSum_congr fun j => ?_
      simp only [map_smul, LinearMap.smul_apply]
      module)

/-- **The Borcherds identity can be checked on a spanning set.** Let the homogeneous vectors `g i` span `V`, and let the
operators `act n a = a₍ₙ₎` on `M` be linear in `a`. Assume the truncation property for the vectors `g i`, the vacuum
axioms, and the Borcherds identity for all pairs `g i`, `g i'`. Then the operators define a module over `V`. -/
def ofSpan (act : ℤ → V →ₗ[R] Module.End R M)
    (trunc : ∀ i v, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → act n (g i) v = 0)
    (vac_neg_one : ∀ v, act (-1) (vac (𝕜 := R)) v = v)
    (vac_ne : ∀ (n : ℤ) v, n ≠ -1 → act n (vac (𝕜 := R)) v = 0)
    (borcherds : ∀ i i' v (m n k : ℤ),
      finiteSum (fun j => genChoose (m : R) j • act (m + n - j) (prod (𝕜 := R) (k + j) (g i) (g i')) v) =
        finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) • (act (m + k - j) (g i) (act (n + j) (g i') v) -
          (intSign R k * Parity.koszulSign R (par i) (par i')) • act (n + k - j) (g i') (act (m + j) (g i) v)))) :
    VertexSuperModule R V M :=
  have ht : ∀ a v, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → act n a v = 0 := fun a v => by
    have ha : a ∈ Submodule.span R (Set.range g) := hspan ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact trunc i v
    | zero => exact ⟨0, fun n _ => by rw [map_zero, LinearMap.zero_apply]⟩
    | add x y _ _ hx hy =>
      obtain ⟨N₁, h₁⟩ := hx
      obtain ⟨N₂, h₂⟩ := hy
      exact ⟨N₁ + N₂, fun n hn => by
        rw [map_add, LinearMap.add_apply, h₁ n (by omega), h₂ n (by omega), add_zero]⟩
    | smul c x _ hx =>
      obtain ⟨N, h⟩ := hx
      exact ⟨N, fun n hn => by rw [map_smul, LinearMap.smul_apply, h n hn, smul_zero]⟩
  { act := act
    truncation := ht
    vac_neg_one := vac_neg_one
    vac_ne := vac_ne
    borcherds := fun {p q a b} v m n k ha hb => by
      let L := borcherdsLeft (act := act) v m n k
      let F := borcherdsRight ht (intSign R k * Parity.koszulSign R p q) v m n k
      -- both sides are linear in `b` for fixed `a = g i`, and then in `a` for fixed `b`
      have h₁ : ∀ i, par i = p → L (g i) b = F (g i) b := by
        rintro i rfl
        refine LinearMap.eqOn_span (s := g '' {i | par i = q}) ?_ (mem_span_of_homog hg hspan hb)
        rintro _ ⟨i', rfl, rfl⟩
        exact borcherds i i' v m n k
      refine LinearMap.eqOn_span (f := L.flip b) (g := F.flip b) (s := g '' {i | par i = p}) ?_
        (mem_span_of_homog hg hspan ha)
      rintro _ ⟨i, hi, rfl⟩
      exact h₁ i hi }

end Span

/-! ### Modules over the algebra of a list of operator products -/

section Generators

open LinearOPE

variable {G : Type*} {D : LinearOPE R G} {S : VertexSuperModule R D.Voa M} {N : Submodule R M}

/-- **Stable subspaces can be checked on the generators.** A subspace of a module over `Voa D` that is stable under the
modes of the generators is stable under the modes of all elements of `Voa D`. -/
theorem act_mem_of_gen (hN : ∀ a n, ∀ v ∈ N, S.act n (Voa.gen D a) v ∈ N) (x : D.Voa) (n : ℤ) {v : M}
    (hv : v ∈ N) : S.act n x v ∈ N := by
  let P : Submodule R D.Voa :=
    { carrier := {x | ∀ n, ∀ v ∈ N, S.act n x v ∈ N}
      add_mem' := fun hx hy n v hv => by
        rw [map_add]
        exact add_mem (hx n v hv) (hy n v hv)
      zero_mem' := fun n v _ => by
        rw [map_zero]
        exact zero_mem N
      smul_mem' := fun c x hx n v hv => by
        rw [map_smul]
        exact N.smul_mem c (hx n v hv) }
  refine Voa.mem_of_homog (N := P) (fun n v hv => ?_) (fun a m q w hw hP n v hv => ?_) x n v hv
  · by_cases hn : n = -1
    · rw [hn, S.vac_neg_one]
      exact hv
    · rw [S.vac_ne n v hn]
      exact zero_mem N
  · rw [S.iterate_formula (Voa.gen_homog D a) hw]
    exact finiteSum_mem N fun j => N.smul_mem _ (sub_mem (hN a _ _ (hP _ v hv))
      (N.smul_mem _ (hP _ _ (hN a _ v hv))))

variable {M' : Type*} [AddCommGroup M'] [Module R M']

/-- **Homomorphisms can be checked on the generators.** Let `N` be a subspace of the module `M` over `Voa D` that is
stable under the modes of the generators, and let `θ` be a linear map to a second module that commutes with the modes of
the generators on `N`. Then it commutes with the modes of all elements of `Voa D` on `N`. -/
theorem map_act_of_gen {S' : VertexSuperModule R D.Voa M'}
    (hN : ∀ a n, ∀ v ∈ N, S.act n (Voa.gen D a) v ∈ N) {θ : M →ₗ[R] M'}
    (h : ∀ a n, ∀ v ∈ N, θ (S.act n (Voa.gen D a) v) = S'.act n (Voa.gen D a) (θ v)) (x : D.Voa)
    (n : ℤ) {v : M} (hv : v ∈ N) : θ (S.act n x v) = S'.act n x (θ v) := by
  let P : Submodule R D.Voa :=
    { carrier := {x | ∀ n, ∀ v ∈ N, θ (S.act n x v) = S'.act n x (θ v)}
      add_mem' := fun hx hy n v hv => by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx n v hv, hy n v hv]
      zero_mem' := fun n v _ => by
        rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      smul_mem' := fun c x hx n v hv => by
        rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hx n v hv] }
  refine Voa.mem_of_homog (N := P) (fun n v hv => ?_) (fun a m q w hw hP n v hv => ?_) x n v hv
  · by_cases hn : n = -1
    · rw [hn, S.vac_neg_one, S'.vac_neg_one]
    · rw [S.vac_ne n v hn, S'.vac_ne n _ hn, map_zero]
  · have ha := Voa.gen_homog D a
    obtain ⟨N₁, h₁⟩ := S.truncation_nat w v n
    obtain ⟨N₂, h₂⟩ := S.truncation (Voa.gen D a) v
    rw [S.iterate_formula ha hw, S'.iterate_formula ha hw, map_finiteSum θ ⟨N₁ + N₂, fun j hj => ?_⟩]
    · refine finiteSum_congr fun j => ?_
      rw [map_smul, map_sub, map_smul, h a _ _ (act_mem_of_gen hN w _ hv), hP _ v hv, hP _ _ (hN a _ v hv),
        h a _ v hv]
    · rw [h₁ j (by omega), h₂ j (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]

/-- **A module structure over `Voa D` is determined by the modes of the generators.** -/
theorem ext_of_gen {S S' : VertexSuperModule R D.Voa M}
    (h : ∀ a n v, S.act n (Voa.gen D a) v = S'.act n (Voa.gen D a) v) : S = S' :=
  ext_act fun n x _ => map_act_of_gen (N := ⊤) (θ := LinearMap.id) (fun _ _ _ _ => Submodule.mem_top)
    (fun a n v _ => h a n v) x n Submodule.mem_top

/-! ### The universal property of the vacuum module -/

/-- **The commutators of the modes of the generators** on a module over `Voa D`:
`a₍ₘ₎(b₍ₙ₎v) = (-1)^{|a||b|} b₍ₙ₎(a₍ₘ₎v) + (a₍₀₎b)₍ₘ₊ₙ₎v + m (a₍₁₎b)₍ₘ₊ₙ₋₁₎v`, where the products `a₍₀₎b` and `a₍₁₎b`
are given by the list `D`. The number `D.const a b m n` contains the contributions of the vacuum. -/
theorem comm_gen (S : VertexSuperModule R D.Voa M) (a b : G) (m n : ℤ) (v : M) :
    S.act m (Voa.gen D a) (S.act n (Voa.gen D b) v) =
      Parity.koszulSign R (D.par a) (D.par b) • S.act n (Voa.gen D b) (S.act m (Voa.gen D a) v) +
        Finsupp.linearCombination R (fun c => S.act (m + n) (Voa.gen D c) v) (D.lin a b) +
          D.const a b m n • v := by
  have hO := gen_hasOPE D
  have hv : ∀ (k : ℤ) (r : R), r • S.act k (vac (𝕜 := R)) v = (if k = -1 then r else 0) • v := fun k r => by
    split_ifs with hk
    · rw [hk, S.vac_neg_one]
    · rw [S.vac_ne k v hk, smul_zero, zero_smul]
  have h1 : S.act (m + n) (Finsupp.linearCombination R (Voa.gen D) (D.lin a b)) v =
      Finsupp.linearCombination R (fun c => S.act (m + n) (Voa.gen D c) v) (D.lin a b) :=
    map_linComb ((S.act (m + n)).flip v) _ _
  rw [S.comm_formula (Voa.gen_homog D a) (Voa.gen_homog D b),
    finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [hO.ge_two a b j (by omega), map_zero, LinearMap.zero_apply, smul_zero], Finset.sum_range_succ,
    Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, hO.zero, hO.one, genChoose_zero_right, genChoose_one_right,
    one_smul, sub_zero, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, h1, hv, smul_smul, hv, const, add_smul]
  simp only [show m + n - 1 = -1 ↔ m + n = 0 by omega, add_assoc]

/-- The modes of the generators on a module over `Voa D` satisfy the relations of the mode algebra of `D`. -/
theorem satisfies_gen (S : VertexSuperModule R D.Voa M) :
    ModeAlg.Satisfies D fun a m => (S.act m (Voa.gen D a) : Module.End R M) := fun a b m n =>
  LinearMap.ext fun v => by
    have h := map_linComb (LinearMap.applyₗ (R := R) v)
      (fun c => (S.act (m + n) (Voa.gen D c) : Module.End R M)) (D.lin a b)
    simp only [LinearMap.applyₗ_apply_apply] at h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]
    rw [h]
    exact S.comm_gen a b m n v

/-- **The universal property of the vacuum module.** Let `v₀` be a vector of a module over `Voa D` that is annihilated
by the modes `a₍ₘ₎`, `m ≥ 0`, of all generators `a`. Then there is a linear map from `Voa D` to the module that maps the
vacuum to `v₀` and commutes with the modes of the generators. -/
theorem exists_vacuumMap (S : VertexSuperModule R D.Voa M) {v₀ : M}
    (h : ∀ a (m : ℤ), 0 ≤ m → S.act m (Voa.gen D a) v₀ = 0) :
    ∃ θ : D.Voa →ₗ[R] M, θ (Voa.vac D) = v₀ ∧
      ∀ a (m : ℤ) v, θ (Voa.op D a m v) = S.act m (Voa.gen D a) (θ v) :=
  ⟨Voa.orbitMap S.satisfies_gen h, Voa.orbitMap_vac _ _, Voa.orbitMap_op _ _⟩

end Generators

end VertexSuperModule

end VertexAlgebraTools
