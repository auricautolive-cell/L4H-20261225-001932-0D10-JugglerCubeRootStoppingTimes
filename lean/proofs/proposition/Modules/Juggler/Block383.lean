import Juggler.Descent

namespace Juggler.Block383

private theorem checked1 : oddBlock 11 3137537 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3139585 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3141633 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3143681 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3137537 ≤ i) (hi : i < 3145729) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3141633
  ·
    by_cases cut1_2 : i < 3139585
    ·
      exact oddBlockSound 11 3137537 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3139585 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3143681
    ·
      exact oddBlockSound 11 3141633 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3143681 checked4 i (by omega) (by omega)

end Juggler.Block383
