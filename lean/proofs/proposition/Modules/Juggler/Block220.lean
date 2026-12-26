import Juggler.Descent

namespace Juggler.Block220

private theorem checked1 : oddBlock 11 1802241 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1804289 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1806337 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1808385 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1802241 ≤ i) (hi : i < 1810433) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1806337
  ·
    by_cases cut1_2 : i < 1804289
    ·
      exact oddBlockSound 11 1802241 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1804289 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1808385
    ·
      exact oddBlockSound 11 1806337 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1808385 checked4 i (by omega) (by omega)

end Juggler.Block220
