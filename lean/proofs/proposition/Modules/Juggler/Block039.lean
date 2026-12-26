import Juggler.Descent

namespace Juggler.Block039

private theorem checked1 : oddBlock 11 319489 = true := by decide +kernel
private theorem checked2 : oddBlock 11 321537 = true := by decide +kernel
private theorem checked3 : oddBlock 11 323585 = true := by decide +kernel
private theorem checked4 : oddBlock 11 325633 = true := by decide +kernel

theorem covered (i : Nat) (lo : 319489 ≤ i) (hi : i < 327681) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 323585
  ·
    by_cases cut1_2 : i < 321537
    ·
      exact oddBlockSound 11 319489 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 321537 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 325633
    ·
      exact oddBlockSound 11 323585 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 325633 checked4 i (by omega) (by omega)

end Juggler.Block039
