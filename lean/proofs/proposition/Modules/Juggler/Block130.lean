import Juggler.Descent

namespace Juggler.Block130

private theorem checked1 : oddBlock 11 1064961 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1067009 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1069057 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1071105 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1064961 ≤ i) (hi : i < 1073153) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1069057
  ·
    by_cases cut1_2 : i < 1067009
    ·
      exact oddBlockSound 11 1064961 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1067009 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1071105
    ·
      exact oddBlockSound 11 1069057 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1071105 checked4 i (by omega) (by omega)

end Juggler.Block130
