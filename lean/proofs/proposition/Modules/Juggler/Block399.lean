import Juggler.Descent

namespace Juggler.Block399

private theorem checked1 : oddBlock 11 3268609 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3270657 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3272705 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3274753 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3268609 ≤ i) (hi : i < 3276801) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3272705
  ·
    by_cases cut1_2 : i < 3270657
    ·
      exact oddBlockSound 11 3268609 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3270657 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3274753
    ·
      exact oddBlockSound 11 3272705 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3274753 checked4 i (by omega) (by omega)

end Juggler.Block399
