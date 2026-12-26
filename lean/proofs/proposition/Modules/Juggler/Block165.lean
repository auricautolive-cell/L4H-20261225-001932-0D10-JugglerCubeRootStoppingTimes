import Juggler.Descent

namespace Juggler.Block165

private theorem checked1 : oddBlock 11 1351681 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1353729 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1355777 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1357825 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1351681 ≤ i) (hi : i < 1359873) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1355777
  ·
    by_cases cut1_2 : i < 1353729
    ·
      exact oddBlockSound 11 1351681 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1353729 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1357825
    ·
      exact oddBlockSound 11 1355777 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1357825 checked4 i (by omega) (by omega)

end Juggler.Block165
