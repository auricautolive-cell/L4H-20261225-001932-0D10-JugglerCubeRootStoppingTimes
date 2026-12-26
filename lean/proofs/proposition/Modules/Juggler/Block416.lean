import Juggler.Descent

namespace Juggler.Block416

private theorem checked1 : oddBlock 11 3407873 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3409921 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3411969 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3414017 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3407873 ≤ i) (hi : i < 3416065) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3411969
  ·
    by_cases cut1_2 : i < 3409921
    ·
      exact oddBlockSound 11 3407873 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3409921 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3414017
    ·
      exact oddBlockSound 11 3411969 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3414017 checked4 i (by omega) (by omega)

end Juggler.Block416
