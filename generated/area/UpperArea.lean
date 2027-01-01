import UpperAreaCore
import UpperAreaProof
import UpperAreaControl
import UpperCompactPart000
import UpperDensePart000
import UpperDensePart001
import UpperDensePart002
import UpperDensePart003
import UpperDensePart004
import UpperDensePart005
import UpperDensePart006
import UpperDensePart007
import UpperDensePart008
import UpperDensePart009
import UpperDensePart010
import UpperDensePart011
import UpperDensePart012
import UpperDensePart013
import UpperDensePart014
import UpperDensePart015
import UpperDensePart016
import UpperDensePart017
import UpperDensePart018
import UpperDensePart019
import UpperDensePart020
import UpperDensePart021
import UpperDensePart022
import UpperDensePart023
import UpperDensePart024
import UpperDensePart025
import UpperDensePart026
import UpperDensePart027
import UpperDensePart028
import UpperDensePart029
import UpperDensePart030

namespace UpperArea
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

def compact : List Line := compactPart000
theorem compact_scan : scan ⟨⟨-49956692479810387442612986,86627529553125640788457953,50007127189244354917749142⟩,⟨-50000000000000000000000000,86602540378443864676372317,50000000000000000001000001⟩⟩ compact =
    ⟨⟨⟨-49956692479810387442612986,86627529553125640788457953,50007127189244354917749142⟩,⟨-50000000000000000000000000,86602540378443864676372317,50000000000000000001000001⟩⟩, 746, 1, 844074164715791349748763662782783363, true⟩ :=
  compactPart000_scan

theorem compact_certificate :
    compact.length = 746 ∧ Ordered compact ∧ shoelace compact < (84407416471579134975 : Rat) / 100000000000000000000 :=
  certify compact_scan (by decide) (by decide +kernel)
theorem compact_lt : shoelace compact < (84407416471579134975 : Rat) / 100000000000000000000 :=
  compact_certificate.2.2

#check compact_certificate
#check compact_lt
#print axioms compact_certificate
#print axioms compact_lt

def dense : List Line := ((((densePart000 ++ (densePart001 ++ densePart002)) ++ ((densePart003 ++ densePart004) ++ (densePart005 ++ densePart006))) ++ (((densePart007 ++ densePart008) ++ (densePart009 ++ densePart010)) ++ ((densePart011 ++ densePart012) ++ (densePart013 ++ densePart014)))) ++ ((((densePart015 ++ densePart016) ++ (densePart017 ++ densePart018)) ++ ((densePart019 ++ densePart020) ++ (densePart021 ++ densePart022))) ++ (((densePart023 ++ densePart024) ++ (densePart025 ++ densePart026)) ++ ((densePart027 ++ densePart028) ++ (densePart029 ++ densePart030)))))
theorem dense_scan : scan ⟨⟨-49999548944424027202089101,86602800793935909213332072,50000074177128626364164673⟩,⟨-50000000000000000000000000,86602540378443864676372317,50000000000000000001000001⟩⟩ dense =
    ⟨⟨⟨-49999548944424027202089101,86602800793935909213332072,50000074177128626364164673⟩,⟨-50000000000000000000000000,86602540378443864676372317,50000000000000000001000001⟩⟩, 30764, 1, 844074161859836395469839054685190448, true⟩ :=
  (glue (glue (glue (glue densePart000_scan (glue densePart001_scan densePart002_scan)) (glue (glue densePart003_scan densePart004_scan) (glue densePart005_scan densePart006_scan))) (glue (glue (glue densePart007_scan densePart008_scan) (glue densePart009_scan densePart010_scan)) (glue (glue densePart011_scan densePart012_scan) (glue densePart013_scan densePart014_scan)))) (glue (glue (glue (glue densePart015_scan densePart016_scan) (glue densePart017_scan densePart018_scan)) (glue (glue densePart019_scan densePart020_scan) (glue densePart021_scan densePart022_scan))) (glue (glue (glue densePart023_scan densePart024_scan) (glue densePart025_scan densePart026_scan)) (glue (glue densePart027_scan densePart028_scan) (glue densePart029_scan densePart030_scan)))))

theorem dense_certificate :
    dense.length = 30764 ∧ Ordered dense ∧ shoelace dense < (84407416185983639547 : Rat) / 100000000000000000000 :=
  certify dense_scan (by decide) (by decide +kernel)
theorem dense_lt : shoelace dense < (84407416185983639547 : Rat) / 100000000000000000000 :=
  dense_certificate.2.2

#check dense_certificate
#check dense_lt
#print axioms dense_certificate
#print axioms dense_lt

#print UpperArea.Line
#print meet
#print wedge
#print divisor
#print fanTerm
#print fanSum
#print start
#print shoelace
#print Ordered
#print edgeCheck
#check certify
#print axioms certify
end UpperArea
