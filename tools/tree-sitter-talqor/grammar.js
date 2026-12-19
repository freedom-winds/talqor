const PREC = {
  call: 15,
  unary: 14,
  power: 13,
  multiplicative: 12,
  additive: 11,
  shift: 10,
  bit_and: 9,
  bit_xor: 8,
  bit_or: 7,
  range: 6,
  compare: 5,
  equality: 4,
  logical_and: 3,
  logical_or: 2,
  cast: 1,
};

const commaSep1 = (rule) => seq(rule, repeat(seq(',', rule)), optional(','));
const commaSep = (rule) => seq(rule, repeat(seq(',', rule)));

const fnHead = () => choice('fn', seq('def', 'func'));
const iterHead = () => choice('iter', seq('def', 'iter'));
const classHead = () => choice('class', seq('def', 'class'));
const structHead = () => choice('struct', seq('def', 'structure'));
const ident = ($) => choice($.identifier, alias('private', $.identifier));

const conditionHeader = ($) => choice(
  $._parenthesized_condition,
  field('condition', $.expression),
);

module.exports = grammar({
  name: 'talqor',

  extras: ($) => [
    /\s/,
    $.comment,
  ],

  word: ($) => $.identifier,

  conflicts: ($) => [
    [$.declaration, $.statement],
    [$.block, $.dict_literal],
    [$.struct_literal, $.expression],
    [$.qualified_name, $.expression],
    [$.qualified_name, $.vector_literal],
    [$.expression, $.arrow_parameter],
    [$.qualified_name, $.expression, $.arrow_parameter],
    [$.parenthesized_expression, $.tuple_expression, $.arrow_function, $.cast_expression],
    [$.function_declaration, $.anonymous_function],
  ],

  supertypes: ($) => [
    $.declaration,
    $.statement,
    $.expression,
    $.literal,
  ],

  rules: {
    source_file: ($) => repeat(choice($.declaration, $.statement)),

    declaration: ($) => choice(
      $.import_declaration,
      $.export_declaration,
      $.extern_declaration,
      alias($.exported_variable_declaration, $.variable_declaration),
      $.variable_declaration,
      $.function_declaration,
      $.iterator_declaration,
      $.class_declaration,
      $.structure_declaration,
      $.enum_declaration,
    ),

    statement: ($) => choice(
      $.variable_declaration,
      $.assignment_statement,
      $.expression_statement,
      $.if_statement,
      $.match_statement,
      $.while_statement,
      $.for_statement,
      $.break_statement,
      $.continue_statement,
      $.return_statement,
      $.try_statement,
      $.raise_statement,
      $.giveup_statement,
      $.yield_statement,
      $.block,
    ),

    comment: (_) => token(choice(
      seq('//', /[^\n]*/),
      seq('/*', /[^*]*\*+([^/*][^*]*\*+)*\//),
    )),

    identifier: (_) => /[A-Za-z_][A-Za-z0-9_]*/,

    module_path: ($) => seq(ident($), repeat(seq('.', ident($)))),
    qualified_name: ($) => seq(
      choice(ident($), alias('vector', $.identifier)),
      repeat(seq('.', choice(ident($), alias('vector', $.identifier), alias('none', $.identifier)))),
    ),

    import_declaration: ($) => choice(
      seq(
        'import',
        field('module', $.module_path),
        optional(seq('as', field('alias', ident($)))),
        optional(';'),
      ),
      seq(
        'from',
        field('module', $.module_path),
        field('mode', optional(choice('strict', 'loose'))),
        'import',
        field('items', choice('*', commaSep(ident($)))),
        optional(seq('as', field('alias', ident($)))),
        optional(';'),
      ),
    ),

    export_declaration: ($) => seq(
      'export',
      field('items', commaSep(ident($))),
      optional(';'),
    ),

    extern_declaration: ($) => seq(
      'extern',
      field('abi', $.string_literal),
      fnHead(),
      field('name', ident($)),
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      optional(';'),
    ),

    exported_variable_declaration: ($) => seq(
      'export',
      field('kind', 'const'),
      field('name', ident($)),
      optional(seq(':', field('type', $.type_reference))),
      optional(seq('=', field('value', $.expression))),
      optional(';'),
    ),

    variable_declaration: ($) => seq(
      choice(
        seq(field('kind', choice('let', 'const')), optional('weak')),
        field('kind', 'weak'),
        field('kind', choice('global', 'local')),
      ),
      field('name', ident($)),
      optional(seq(':', field('type', $.type_reference))),
      optional(seq('=', field('value', $.expression))),
      optional(';'),
    ),

    function_declaration: ($) => seq(
      repeat($.annotation),
      optional('async'),
      fnHead(),
      field('name', ident($)),
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      field('body', $.block),
    ),

    iterator_declaration: ($) => seq(
      repeat($.annotation),
      iterHead(),
      field('name', ident($)),
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      field('body', $.block),
    ),

    class_declaration: ($) => seq(
      repeat($.annotation),
      classHead(),
      field('name', ident($)),
      optional(seq(':', field('superclass', ident($)))),
      field('body', $.class_body),
    ),

    structure_declaration: ($) => seq(
      repeat($.annotation),
      structHead(),
      field('name', ident($)),
      field('body', $.structure_body),
    ),

    enum_declaration: ($) => seq(
      repeat($.annotation),
      'enum',
      field('name', ident($)),
      field('body', $.enum_body),
    ),

    class_body: ($) => seq(
      '{',
      repeat(choice($.field_declaration, $.method_declaration)),
      '}',
    ),

    structure_body: ($) => seq(
      '{',
      repeat(choice($.field_declaration, $.method_declaration)),
      '}',
    ),

    enum_body: ($) => seq(
      '{',
      repeat(seq($.enum_variant, optional(choice(',', ';')))),
      '}',
    ),

    enum_variant: ($) => seq(
      field('name', ident($)),
      optional(seq('(', commaSep1(field('payload', $.type_reference)), ')')),
      optional(seq('=', field('value', $.expression))),
    ),

    method_declaration: ($) => seq(
      repeat($.annotation),
      optional('private'),
      optional('override'),
      optional('async'),
      fnHead(),
      field('name', ident($)),
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      field('body', $.block),
    ),

    field_declaration: ($) => seq(
      repeat($.annotation),
      optional('private'),
      optional(field('kind', choice('let', 'const'))),
      optional('weak'),
      field('name', ident($)),
      choice(
        seq(
          ':',
          field('type', $.type_reference),
          optional(seq('=', field('value', $.expression))),
        ),
        seq(
          '=',
          field('value', $.expression),
        ),
      ),
      optional(choice(',', ';')),
    ),

    annotation: ($) => seq(
      '@',
      field('name', ident($)),
    ),

    parameter_list: ($) => seq(
      '(',
      optional(commaSep1($.parameter)),
      ')',
    ),

    parameter: ($) => seq(
      optional('...'),
      field('name', ident($)),
      ':',
      field('type', $.type_reference),
      optional(seq('=', field('default', $.expression))),
    ),

    function_type: ($) => prec.right(seq(
      'fn',
      '(',
      optional(commaSep1(field('parameter_type', $.type_reference))),
      ')',
      optional(seq('->', field('return_type', $.type_reference))),
    )),

    type_reference: ($) => choice(
      $.function_type,
      prec.right(seq(
        '(',
        $.function_type,
        ')',
        optional('?'),
      )),
      prec.right(seq(
        field('name', $.qualified_name),
        optional(seq(
          '[',
          commaSep1(field('type_argument', $.type_reference)),
          ']',
        )),
        optional('?'),
      )),
    ),

    block: ($) => prec.dynamic(1, seq(
      '{',
      repeat(choice($.statement, $._disallowed_block_export)),
      '}',
    )),

    _disallowed_block_export: ($) => seq('export', $._unmatchable),
    _unmatchable: (_) => token(prec(-1, /\x00\x01\x02/)),

    _parenthesized_condition: ($) => prec(1, seq(
      '(',
      field('condition', $.expression),
      ')',
    )),

    if_statement: ($) => seq(
      'if',
      conditionHeader($),
      field('body', $.block),
      repeat($.elif_clause),
      optional($.else_clause),
    ),

    elif_clause: ($) => seq(
      choice('elif', seq('else', 'if')),
      conditionHeader($),
      field('body', $.block),
    ),

    else_clause: ($) => seq(
      'else',
      field('body', $.block),
    ),

    match_statement: ($) => seq(
      'match',
      field('value', $.expression),
      '{',
      repeat(seq($.match_statement_arm, optional(choice(',', ';')))),
      '}',
    ),

    match_statement_arm: ($) => seq(
      field('pattern', $.match_pattern),
      '=>',
      field('body', choice($.block, $.statement)),
    ),

    match_expression: ($) => seq(
      'match',
      field('value', $.expression),
      '{',
      repeat(seq($.match_expression_arm, optional(choice(',', ';')))),
      '}',
    ),

    match_expression_arm: ($) => seq(
      field('pattern', $.match_pattern),
      '=>',
      field('body', $.expression),
    ),

    match_pattern: ($) => choice(
      '_',
      $.enum_variant_pattern,
      seq(optional('-'), $.integer_literal),
      seq(optional('-'), $.float_literal),
      $.true_literal,
      $.false_literal,
      $.string_literal,
      $.none_literal,
    ),

    enum_variant_pattern: ($) => seq(
      field('enum', ident($)),
      '.',
      field('variant', ident($)),
      optional(seq('(', optional(commaSep1(choice('_', ident($)))), ')')),
    ),

    while_statement: ($) => seq(
      'while',
      conditionHeader($),
      field('body', $.block),
    ),

    for_statement: ($) => seq(
      'for',
      field('variable', ident($)),
      'in',
      field('iterable', $.expression),
      optional('run'),
      field('body', $.block),
    ),

    break_statement: (_) => seq('break', optional(';')),
    continue_statement: (_) => seq('continue', optional(';')),

    return_statement: ($) => choice(
      prec.right(seq('return', field('value', $.expression), optional(';'))),
      prec.right(-1, seq('return', optional(';'))),
    ),

    try_statement: ($) => seq(
      'try',
      field('body', $.block),
      repeat($.except_clause),
      optional($.finally_clause),
    ),

    except_clause: ($) => seq(
      'except',
      '(',
      field('type', $.type_reference),
      optional(field('name', ident($))),
      ')',
      field('body', $.block),
    ),

    finally_clause: ($) => seq(
      'finally',
      field('body', $.block),
    ),

    raise_statement: ($) => seq('raise', field('value', $.expression), optional(';')),
    giveup_statement: ($) => seq('giveup', field('value', $.expression), optional(';')),
    yield_statement: ($) => seq('yield', field('value', $.expression), optional(';')),

    assignment_statement: ($) => seq(
      field('target', choice(ident($), $.member_expression, $.subscript_expression)),
      choice('=', '+=', '-=', '*=', '/=', '%=', '<<=', '>>='),
      field('value', $.expression),
      optional(';'),
    ),

    expression_statement: ($) => seq($.expression, optional(';')),

    expression: ($) => choice(
      $.cast_expression,
      $.anonymous_function,
      $.match_expression,
      $.arrow_function,
      $.range_expression,
      $.binary_expression,
      $.unary_expression,
      $.call_expression,
      $.subscript_expression,
      $.member_expression,
      $.new_expression,
      $.struct_literal,
      $.list_fill_expression,
      $.list_literal,
      $.tuple_expression,
      $.dict_literal,
      $.vector_literal,
      $.parenthesized_expression,
      $.literal,
      $.self_expression,
      ident($),
    ),

    anonymous_function: ($) => seq(
      optional('async'),
      fnHead(),
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      field('body', $.block),
    ),

    arrow_function: ($) => seq(
      '(',
      optional(field('parameters', commaSep1($.arrow_parameter))),
      ')',
      '=>',
      field('body', $.expression),
    ),

    arrow_parameter: ($) => seq(
      field('name', ident($)),
      optional(seq(':', field('type', $.type_reference))),
    ),

    parenthesized_expression: ($) => seq(
      '(',
      field('value', $.expression),
      ')',
    ),

    tuple_expression: ($) => choice(
      seq('(', field('first', $.expression), ',', ')'),
      seq('(', field('first', $.expression), ',', commaSep1($.expression), ')'),
    ),

    list_fill_expression: ($) => seq(
      '[',
      field('value', $.expression),
      ';',
      field('count', $.expression),
      ']',
    ),

    list_literal: ($) => seq(
      '[',
      optional(commaSep1($.expression)),
      ']',
    ),

    dict_literal: ($) => seq(
      '{',
      optional(commaSep1($.dict_entry)),
      '}',
    ),

    dict_entry: ($) => seq(
      field('key', $.expression),
      ':',
      field('value', $.expression),
    ),

    vector_literal: ($) => seq(
      'vector',
      '[',
      optional(commaSep1($.expression)),
      ']',
    ),

    new_expression: ($) => seq(
      'new',
      field('type', $.type_reference),
      '(',
      optional(field('arguments', $.argument_list)),
      ')',
    ),

    struct_literal: ($) => prec.dynamic(1, seq(
      field('type', ident($)),
      field('body', $.struct_body),
    )),

    struct_body: ($) => seq(
      '{',
      optional(commaSep1($.struct_field)),
      '}',
    ),

    struct_field: ($) => seq(
      field('name', ident($)),
      ':',
      field('value', $.expression),
    ),

    argument_list: ($) => commaSep1($.argument),

    argument: ($) => choice(
      seq(
        field('name', ident($)),
        '=',
        field('value', $.expression),
      ),
      seq('...', field('value', $.expression)),
      field('value', $.expression),
    ),

    slice_or_index: ($) => choice(
      $.expression,
      seq(
        optional(field('start', $.expression)),
        ':',
        optional(field('end', $.expression)),
        optional(seq(':', optional(field('step', $.expression)))),
      ),
    ),

    call_expression: ($) => prec.left(PREC.call, seq(
      field('function', $.expression),
      '(',
      optional(field('arguments', $.argument_list)),
      ')',
    )),

    subscript_expression: ($) => prec.left(PREC.call, seq(
      field('object', $.expression),
      '[',
      field('index', $.slice_or_index),
      ']',
    )),

    member_expression: ($) => prec.left(PREC.call, seq(
      field('object', $.expression),
      '.',
      field('property', ident($)),
    )),

    unary_expression: ($) => prec.right(PREC.unary, seq(
      choice('!', 'not', '~', '-', 'await'),
      field('operand', $.expression),
    )),

    range_expression: ($) => prec.left(PREC.range, seq(
      field('start', $.expression),
      '..',
      field('end', $.expression),
    )),

    binary_expression: ($) => choice(
      prec.left(PREC.logical_or, seq(field('left', $.expression), choice('||', 'or'), field('right', $.expression))),
      prec.left(PREC.logical_and, seq(field('left', $.expression), choice('&&', 'and'), field('right', $.expression))),
      prec.left(PREC.equality, seq(field('left', $.expression), choice('==', '!=', '==='), field('right', $.expression))),
      prec.left(PREC.compare, seq(field('left', $.expression), choice('<', '>', '<=', '>='), field('right', $.expression))),
      prec.left(PREC.bit_or, seq(field('left', $.expression), '|', field('right', $.expression))),
      prec.left(PREC.bit_xor, seq(field('left', $.expression), '^^', field('right', $.expression))),
      prec.left(PREC.bit_and, seq(field('left', $.expression), '&', field('right', $.expression))),
      prec.left(PREC.shift, seq(field('left', $.expression), choice('<<', '>>'), field('right', $.expression))),
      prec.left(PREC.additive, seq(field('left', $.expression), choice('+', '-'), field('right', $.expression))),
      prec.left(PREC.multiplicative, seq(field('left', $.expression), choice('*', '/', '%'), field('right', $.expression))),
      prec.right(PREC.power, seq(field('left', $.expression), '^', field('right', $.expression))),
    ),

    cast_expression: ($) => prec.dynamic(1, prec.right(PREC.cast, seq(
      '(',
      field('type', $.type_reference),
      ')',
      '(',
      field('value', $.expression),
      ')',
    ))),

    literal: ($) => choice(
      $.high_precision_literal,
      $.float_literal,
      $.integer_literal,
      $.char_literal,
      $.string_literal,
      $.true_literal,
      $.false_literal,
      $.none_literal,
    ),

    integer_literal: (_) => token(choice(
      /0[bB][01_]+(?:[iu][0-9]+)?/,
      /0[xX][0-9a-fA-F_]+(?:[iu][0-9]+)?/,
      /\d[\d_]*(?:[iu][0-9]+)?/,
    )),

    float_literal: (_) => token(choice(
      /\d[\d_]*\.\d[\d_]*(?:[eE][+-]?\d+)?(?:f[0-9]+|d[0-9]+)?/,
      /\d[\d_]*(?:[eE][+-]?\d+)(?:f[0-9]+|d[0-9]+)?/,
    )),

    high_precision_literal: (_) => token(/\d[\d_]*\.\d[\d_]*h[0-9]+/),

    char_literal: (_) => token(seq("'", choice(/\\./, /[^'\\\n]/), "'")),
    string_literal: (_) => token(seq('"', repeat(choice(/[^"\\]/, /\\./)), '"')),

    true_literal: (_) => 'true',
    false_literal: (_) => 'false',
    none_literal: (_) => 'none',
    self_expression: (_) => 'self',
  },
});
