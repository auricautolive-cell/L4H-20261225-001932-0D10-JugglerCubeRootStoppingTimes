import Juggler.Descent

namespace Juggler.Block247

private theorem checked1 : oddBlock 11 2023425 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2025473 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2027521 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2029569 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2023425 ≤ i) (hi : i < 2031617) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2027521
  ·
    by_cases cut1_2 : i < 2025473
    ·
      exact oddBlockSound 11 2023425 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2025473 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2029569
    ·
      exact oddBlockSound 11 2027521 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2029569 checked4 i (by omega) (by omega)

end Juggler.Block247
