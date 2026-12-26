import Juggler.Descent

namespace Juggler.Block056

private theorem checked1 : oddBlock 11 458753 = true := by decide +kernel
private theorem checked2 : oddBlock 11 460801 = true := by decide +kernel
private theorem checked3 : oddBlock 11 462849 = true := by decide +kernel
private theorem checked4 : oddBlock 11 464897 = true := by decide +kernel

theorem covered (i : Nat) (lo : 458753 ≤ i) (hi : i < 466945) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 462849
  ·
    by_cases cut1_2 : i < 460801
    ·
      exact oddBlockSound 11 458753 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 460801 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 464897
    ·
      exact oddBlockSound 11 462849 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 464897 checked4 i (by omega) (by omega)

end Juggler.Block056
