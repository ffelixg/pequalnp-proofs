import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5557 : (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1530423522 : Nat) + (2222584643 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  let cubes : Fin 15 → Fin 6 → Fin 3 := ![![1, 1, 0, 1, 2, 0], ![1, 1, 0, 0, 1, 2], ![2, 0, 1, 0, 1, 2], ![0, 1, 0, 1, 1, 1], ![1, 1, 1, 1, 2, 1], ![1, 0, 0, 0, 0, 2], ![0, 1, 1, 2, 0, 2], ![1, 2, 1, 0, 0, 0], ![1, 0, 1, 1, 0, 2], ![0, 0, 2, 1, 1, 0], ![1, 2, 0, 1, 1, 0], ![0, 1, 1, 1, 2, 0], ![0, 0, 0, 0, 2, 1], ![2, 0, 2, 1, 0, 1], ![0, 1, 1, 0, 2, 1]]
  refine ⟨Finset.univ.image cubes, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by decide)
  · simp only [Finset.exists_mem_image, Finset.mem_univ, true_and]
    decide +kernel
