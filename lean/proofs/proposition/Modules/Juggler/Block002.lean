import Juggler.Descent

namespace Juggler.Block002

private theorem checked1 : oddBlock 11 16385 = true := by decide +kernel
private theorem checked2 : oddBlock 11 18433 = true := by decide +kernel
private theorem checked3 : oddBlock 11 20481 = true := by decide +kernel
private theorem checked4 : oddBlock 11 22529 = true := by decide +kernel

theorem covered (i : Nat) (lo : 16385 ≤ i) (hi : i < 24577) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 20481
  ·
    by_cases cut1_2 : i < 18433
    ·
      exact oddBlockSound 11 16385 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 18433 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 22529
    ·
      exact oddBlockSound 11 20481 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 22529 checked4 i (by omega) (by omega)

end Juggler.Block002
