import Juggler.Descent

namespace Juggler.Block332

private theorem checked1 : oddBlock 11 2719745 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2721793 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2723841 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2725889 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2719745 ≤ i) (hi : i < 2727937) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2723841
  ·
    by_cases cut1_2 : i < 2721793
    ·
      exact oddBlockSound 11 2719745 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2721793 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2725889
    ·
      exact oddBlockSound 11 2723841 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2725889 checked4 i (by omega) (by omega)

end Juggler.Block332
