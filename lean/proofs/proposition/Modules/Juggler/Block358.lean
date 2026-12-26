import Juggler.Descent

namespace Juggler.Block358

private theorem checked1 : oddBlock 11 2932737 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2934785 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2936833 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2938881 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2932737 ≤ i) (hi : i < 2940929) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2936833
  ·
    by_cases cut1_2 : i < 2934785
    ·
      exact oddBlockSound 11 2932737 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2934785 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2938881
    ·
      exact oddBlockSound 11 2936833 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2938881 checked4 i (by omega) (by omega)

end Juggler.Block358
