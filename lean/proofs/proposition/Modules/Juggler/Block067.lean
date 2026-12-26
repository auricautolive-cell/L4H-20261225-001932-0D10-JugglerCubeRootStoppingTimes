import Juggler.Descent

namespace Juggler.Block067

private theorem checked1 : oddBlock 11 548865 = true := by decide +kernel
private theorem checked2 : oddBlock 11 550913 = true := by decide +kernel
private theorem checked3 : oddBlock 11 552961 = true := by decide +kernel
private theorem checked4 : oddBlock 11 555009 = true := by decide +kernel

theorem covered (i : Nat) (lo : 548865 ≤ i) (hi : i < 557057) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 552961
  ·
    by_cases cut1_2 : i < 550913
    ·
      exact oddBlockSound 11 548865 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 550913 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 555009
    ·
      exact oddBlockSound 11 552961 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 555009 checked4 i (by omega) (by omega)

end Juggler.Block067
