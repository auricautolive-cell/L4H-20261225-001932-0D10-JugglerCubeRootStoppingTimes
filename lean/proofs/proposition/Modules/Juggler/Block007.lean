import Juggler.Descent

namespace Juggler.Block007

private theorem checked1 : oddBlock 11 57345 = true := by decide +kernel
private theorem checked2 : oddBlock 11 59393 = true := by decide +kernel
private theorem checked3 : oddBlock 11 61441 = true := by decide +kernel
private theorem checked4 : oddBlock 11 63489 = true := by decide +kernel

theorem covered (i : Nat) (lo : 57345 ≤ i) (hi : i < 65537) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 61441
  ·
    by_cases cut1_2 : i < 59393
    ·
      exact oddBlockSound 11 57345 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 59393 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 63489
    ·
      exact oddBlockSound 11 61441 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 63489 checked4 i (by omega) (by omega)

end Juggler.Block007
