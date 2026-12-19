(comment) @comment

[
  "fn"
  "struct"
  "enum"
  "class"
  "structure"
  "def"
  "func"
  "iter"
  "let"
  "const"
  "global"
  "local"
  "weak"
  "if"
  "elif"
  "else"
  "match"
  "while"
  "for"
  "in"
  "run"
  "return"
  "break"
  "continue"
  "import"
  "from"
  "as"
  "export"
  "strict"
  "loose"
  "extern"
  "async"
  "await"
  "try"
  "except"
  "finally"
  "raise"
  "giveup"
  "yield"
  "new"
  "vector"
] @keyword

[
  "and"
  "or"
  "not"
] @keyword.operator

[
  (integer_literal)
  (float_literal)
  (high_precision_literal)
] @number

(char_literal) @string
(string_literal) @string

(field_declaration "private" @keyword)
(method_declaration "private" @keyword)

(annotation name: (identifier) @attribute)
(true_literal) @constant.builtin
(false_literal) @constant.builtin
(none_literal) @constant.builtin
(self_expression) @variable.builtin

(function_declaration name: (identifier) @function)
(method_declaration name: (identifier) @function)
(iterator_declaration name: (identifier) @function)
(extern_declaration name: (identifier) @function)
(anonymous_function) @function
(arrow_function) @function

(class_declaration name: (identifier) @type)
(structure_declaration name: (identifier) @type)
(enum_declaration name: (identifier) @type)
(enum_variant name: (identifier) @constant)
(enum_variant_pattern enum: (identifier) @type variant: (identifier) @constant)
(struct_literal type: (identifier) @type)

(variable_declaration name: (identifier) @variable)
(parameter name: (identifier) @variable.parameter)
(arrow_parameter name: (identifier) @variable.parameter)
(for_statement variable: (identifier) @variable)
(field_declaration name: (identifier) @property)
(struct_field name: (identifier) @property)
(member_expression property: (identifier) @property)
(argument name: (identifier) @label)

(type_reference name: (qualified_name) @type)
(extern_declaration abi: (string_literal) @string.special)
