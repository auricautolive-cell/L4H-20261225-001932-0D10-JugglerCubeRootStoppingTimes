import Juggler.Descent

namespace Juggler.Block200

private theorem checked1 : oddBlock 11 1638401 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1640449 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1642497 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1644545 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1638401 ≤ i) (hi : i < 1646593) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1642497
  ·
    by_cases cut1_2 : i < 1640449
    ·
      exact oddBlockSound 11 1638401 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1640449 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1644545
    ·
      exact oddBlockSound 11 1642497 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1644545 checked4 i (by omega) (by omega)

end Juggler.Block200
