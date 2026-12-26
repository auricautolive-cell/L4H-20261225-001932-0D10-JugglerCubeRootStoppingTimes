import Juggler.Descent

namespace Juggler.Block134

private theorem checked1 : oddBlock 11 1097729 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1099777 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1101825 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1103873 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1097729 ≤ i) (hi : i < 1105921) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1101825
  ·
    by_cases cut1_2 : i < 1099777
    ·
      exact oddBlockSound 11 1097729 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1099777 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1103873
    ·
      exact oddBlockSound 11 1101825 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1103873 checked4 i (by omega) (by omega)

end Juggler.Block134
